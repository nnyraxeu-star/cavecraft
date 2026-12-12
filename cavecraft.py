#!/usr/bin/env python3
"""
CAVECRAFT - a small Minecraft-inspired sandbox written in Python (pygame).

Run the game:            python cavecraft.py
Dedicated server:        python cavecraft.py --server [port]
Requires:                pip install pygame

Singleplayer runs a private server inside the game, so singleplayer and
multiplayer share exactly the same rules. Have fun digging. Explore. Experiment.
"""
import base64
import hashlib
import hmac
import json
import math
import os
import pickle
import queue
import random
import socket
import sys
import threading
import time
import traceback
import zlib
from pathlib import Path

try:
    import pygame
except ImportError:  # allows running a dedicated server without pygame
    pygame = None

# ----------------------------------------------------------------------------
# Constants
# ----------------------------------------------------------------------------
W = H = 96
TILE = 32
DAY_LEN = 240.0
TICK = 1 / 30
DEFAULT_PORT = 25565
SAVE_DIR = Path(__file__).resolve().parent / "saves"
PROFILE = SAVE_DIR / "profile.json"
ACCOUNTS_FILE = SAVE_DIR / "accounts.json"

WATER, SAND, GRASS, STONE, TREE, COAL, IRON, PLANKS, CHEST, TABLE, CAVE, BEDROCK, DIAMOND, LAVA, OBSIDIAN = range(15)
SOLID = {WATER, STONE, TREE, COAL, IRON, PLANKS, CHEST, TABLE, BEDROCK, DIAMOND, OBSIDIAN}
# LAVA is walkable but damaging (like real Minecraft lava lakes)

# tile -> (hardness, tool kind, min tier, drop)
BLOCKS = {
    STONE: (3.0, "pick", 1, "cobble"),
    COAL: (3.5, "pick", 1, "coal"),
    IRON: (4.5, "pick", 2, "iron"),
    DIAMOND: (6.0, "pick", 3, "diamond"),
    TREE: (2.0, "axe", 0, "wood"),
    PLANKS: (1.5, "axe", 0, "plank"),
    CHEST: (1.5, "axe", 0, "chest"),
    TABLE: (1.5, "axe", 0, "table"),
    OBSIDIAN: (25.0, "pick", 4, "obsidian"),
    LAVA: (0.0, None, 0, None),  # special: bucket interaction
}
PLACEABLE = {
    "cobble": STONE, "plank": PLANKS, "chest": CHEST, "table": TABLE,
    "obsidian": OBSIDIAN, "lava_bucket": LAVA,  # special handling for bucket
}

MATS = {1: "wood", 2: "stone", 3: "iron", 4: "diamond"}
MAT_ITEM = {1: "plank", 2: "cobble", 3: "iron", 4: "diamond"}
TOOLS = {}
for _kind in ("pick", "axe", "sword"):
    for _tier, _mat in MATS.items():
        TOOLS[f"{_mat}_{_kind}"] = (_kind, _tier)
TOOLS["glitch_pick"] = ("pick", 99)

# Armor pieces: name -> (slot, defense)
# slots: 0=helmet, 1=chest, 2=legs, 3=boots
ARMOR = {}
for _tier, _mat in MATS.items():
    if _tier < 2:
        continue  # no wood armor
    defn = {2: 1, 3: 2, 4: 3}[_tier]  # base defense per piece
    ARMOR[f"{_mat}_helmet"] = (0, defn)
    ARMOR[f"{_mat}_chestplate"] = (1, defn + 1)
    ARMOR[f"{_mat}_leggings"] = (2, defn)
    ARMOR[f"{_mat}_boots"] = (3, defn - 0 if _tier > 2 else 1)

RECIPES = [
    ("plank", 2, {"wood": 1}, False),
    ("stick", 4, {"plank": 2}, False),
    ("table", 1, {"plank": 4}, False),
    ("chest", 1, {"plank": 8}, False),
    ("bucket", 1, {"iron": 3}, True),  # empty bucket
]
for _tier, _mat in MATS.items():
    m = MAT_ITEM[_tier]
    RECIPES.append((f"{_mat}_pick", 1, {m: 3, "stick": 2}, True))
    RECIPES.append((f"{_mat}_axe", 1, {m: 3, "stick": 2}, True))
    RECIPES.append((f"{_mat}_sword", 1, {m: 2, "stick": 1}, True))
    if _tier >= 2:
        RECIPES.append((f"{_mat}_helmet", 1, {m: 5}, True))
        RECIPES.append((f"{_mat}_chestplate", 1, {m: 8}, True))
        RECIPES.append((f"{_mat}_leggings", 1, {m: 7}, True))
        RECIPES.append((f"{_mat}_boots", 1, {m: 4}, True))

# kind: hp, speed, radius, hostile
MOBS = {
    "pig": dict(hp=6, spd=1.3, r=0.35, hostile=False),
    "cow": dict(hp=8, spd=1.0, r=0.4, hostile=False),
    "chicken": dict(hp=3, spd=1.5, r=0.25, hostile=False),
    "zombie": dict(hp=12, spd=2.3, r=0.3, hostile=True),
    "creeper": dict(hp=10, spd=2.1, r=0.3, hostile=True),
}
DROPS = {
    "pig": ("meat", 1, 2), "cow": ("meat", 2, 3), "chicken": ("meat", 1, 1),
    "zombie": ("rotten_flesh", 0, 2), "creeper": ("gunpowder", 0, 2),
}


def damage_of(item):
    kind, tier = TOOLS.get(item, (None, 0))
    if item == "glitch_pick":
        return 9
    if kind == "sword":
        return 2 + tier * 1.5
    if kind == "axe":
        return 1 + tier
    if kind == "pick":
        return 1 + tier * 0.5
    return 1


def stack_max(item):
    if item in TOOLS or item in ARMOR or item in ("bucket", "water_bucket", "lava_bucket"):
        return 1
    return 64


def armor_defense(inv):
    """Sum defense from equipped armor pieces (first 4 slots of inv are armor? or scan)."""
    # Armor is worn by having the pieces in inventory; for simplicity we scan and take best per slot
    best = [0, 0, 0, 0]
    for s in inv:
        if s and s[0] in ARMOR:
            slot, defn = ARMOR[s[0]]
            if defn > best[slot]:
                best[slot] = defn
    return sum(best)


def inv_add(inv, item, n):
    m = stack_max(item)
    for s in inv:
        if n > 0 and s and s[0] == item and s[1] < m:
            k = min(m - s[1], n)
            s[1] += k
            n -= k
    for i, s in enumerate(inv):
        if n <= 0:
            break
        if s is None:
            k = min(m, n)
            inv[i] = [item, k]
            n -= k
    return n


def inv_count(inv, item):
    return sum(s[1] for s in inv if s and s[0] == item)


def inv_take(inv, item, n):
    for i, s in enumerate(inv):
        if n <= 0:
            break
        if s and s[0] == item:
            k = min(s[1], n)
            s[1] -= k
            n -= k
            if s[1] <= 0:
                inv[i] = None


def pretty(item):
    return item.replace("_", " ").title()


# ----------------------------------------------------------------------------
# World generation
# ----------------------------------------------------------------------------
def make_noise(seed, scale, octaves=4):
    rng = random.Random(seed)
    layers = []
    for o in range(octaves):
        s = scale / (2 ** o)
        n = int(W / s) + 3
        grid = [[rng.random() * 2 - 1 for _ in range(n)] for _ in range(n)]
        layers.append((s, grid, 0.5 ** o))
    norm = sum(a for _, _, a in layers)

    def f(x, y):
        v = 0.0
        for s, grid, a in layers:
            gx, gy = x / s, y / s
            ix, iy = int(gx), int(gy)
            fx, fy = gx - ix, gy - iy
            fx = fx * fx * (3 - 2 * fx)
            fy = fy * fy * (3 - 2 * fy)
            top = grid[iy][ix] * (1 - fx) + grid[iy][ix + 1] * fx
            bot = grid[iy + 1][ix] * (1 - fx) + grid[iy + 1][ix + 1] * fx
            v += a * (top * (1 - fy) + bot * fy)
        return v / norm
    return f


def generate_world(seed):
    elev = make_noise(seed, 30)
    forest = make_noise(seed + 1, 12)
    cave = make_noise(seed + 2, 10, 3)
    lava_noise = make_noise(seed + 5, 8, 3)
    rng = random.Random(seed + 3)
    tiles = bytearray(W * H)
    c = W / 2
    for y in range(H):
        for x in range(W):
            if x in (0, W - 1) or y in (0, H - 1):
                tiles[y * W + x] = BEDROCK
                continue
            d = math.hypot(x - c, y - c) / c
            e = elev(x, y) * 1.6 - 0.50 * d ** 2 + 0.25
            if e < -0.22:
                t = WATER
            elif e < -0.15:
                t = SAND
            elif e > 0.30:
                if cave(x, y) > 0.12:
                    # Deep caves can have lava lakes and diamonds
                    if lava_noise(x, y) > 0.55 and e > 0.38:
                        t = LAVA
                    else:
                        t = CAVE
                        r = rng.random()
                        if r < 0.04 and e > 0.40:
                            t = DIAMOND
                        elif r < 0.10:
                            t = COAL
                        elif r < 0.16:
                            t = IRON
                else:
                    r = rng.random()
                    t = STONE
                    if r < 0.06:
                        t = COAL
                    elif r < 0.06 + (0.05 if e > 0.42 else 0.015):
                        t = IRON
                    elif r < 0.06 + 0.05 + 0.008 and e > 0.45:  # rare surface diamonds in high mountains
                        t = DIAMOND
            else:
                t = GRASS
                f = forest(x, y)
                if (f > 0.02 and rng.random() < 0.20) or rng.random() < 0.012:
                    t = TREE
            tiles[y * W + x] = t
    return tiles


# ----------------------------------------------------------------------------
# Server
# ----------------------------------------------------------------------------
class Conn:
    def __init__(self, sock):
        self.sock = sock
        self.lock = threading.Lock()
        self.alive = True
        self.player = None

    def send(self, obj):
        if not self.alive:
            return
        data = (json.dumps(obj, separators=(",", ":")) + "\n").encode()
        try:
            with self.lock:
                self.sock.sendall(data)
        except OSError:
            self.alive = False

    def close(self):
        self.alive = False
        try:
            self.sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        try:
            self.sock.close()
        except OSError:
            pass


class Player:
    def __init__(self, pid, name, conn):
        self.id, self.name, self.conn = pid, name, conn
        self.x = self.y = 0.0
        self.hp = 20
        self.inv = [None] * 18
        self.slot = 0
        self.mx = self.my = 0.0
        self.sprint = False
        self.face = (0.0, 1.0)
        self.dodge_req = False
        self.dash_until = 0.0
        self.dash_cd = 0.0
        self.dash_dir = (0.0, 1.0)
        self.dash_logged = True
        self.blocked = []
        self.mine_t = None
        self.mine_prog = 0.0
        self.mine_last = 0.0
        self.haste = 0
        self.open_chest = None
        self.chest_cache = None
        self.undo_inv = None
        self.undo_t = -99.0
        self.atk_cd = 0.0
        self.alive = True
        self.glitch_got = False
        self.fire_ticks = 0  # for lava damage over time


class Server:
    def __init__(self, host="127.0.0.1", port=0, new=False):
        SAVE_DIR.mkdir(exist_ok=True)
        self.save_path = SAVE_DIR / "world.pkl"
        data = None
        if not new and self.save_path.exists():
            try:
                with open(self.save_path, "rb") as f:
                    data = pickle.load(f)
            except Exception:
                data = None
        self.items, self.mobs, self.players = {}, {}, {}
        self.nid = 1
        self.rng = random.Random()
        if data:
            self.seed = data["seed"]
            self.tiles = bytearray(data["tiles"])
            self.chests = data["chests"]
            self.saved = data["players"]
            self.time = data["time"]
            for it in data.get("items", []):
                it["born"] = 0
                self.items[self.new_id()] = it
        else:
            self.seed = random.randrange(1 << 30)
            self.tiles = generate_world(self.seed)
            self.chests, self.saved, self.time = {}, {}, DAY_LEN * 0.1
        # Accounts live in a separate file so they persist across worlds
        self.accounts = {}
        if ACCOUNTS_FILE.exists():
            try:
                with open(ACCOUNTS_FILE) as f:
                    self.accounts = json.load(f)
            except Exception:
                self.accounts = {}
        # also merge any accounts that were saved inside old world files
        if data and "accounts" in data:
            for k, v in data["accounts"].items():
                if k not in self.accounts:
                    self.accounts[k] = v
        self.spawn = self.find_spawn()
        for kind, n in (("pig", 12), ("cow", 10), ("chicken", 10)):
            for _ in range(n):
                self.spawn_mob(kind, grass_only=True)
        self.q = queue.Queue()
        self.sock = socket.socket()
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind((host, port))
        self.sock.listen(8)
        self.port = self.sock.getsockname()[1]
        self.running = True
        self.t_spawn = 0.0
        threading.Thread(target=self.accept_loop, daemon=True).start()
        self.thread = threading.Thread(target=self.loop, daemon=True)
        self.thread.start()

    # -- helpers ------------------------------------------------------------
    def new_id(self):
        self.nid += 1
        return self.nid

    def tile(self, x, y):
        if 0 <= x < W and 0 <= y < H:
            return self.tiles[y * W + x]
        return BEDROCK

    def set_tile(self, x, y, v):
        self.tiles[y * W + x] = v
        self.broadcast({"t": "b", "x": x, "y": y, "v": v})

    def solid_at(self, x, y):
        return self.tile(int(math.floor(x)), int(math.floor(y))) in SOLID

    def box_hits(self, cx, cy, r):
        for tx in range(int(math.floor(cx - r)), int(math.floor(cx + r)) + 1):
            for ty in range(int(math.floor(cy - r)), int(math.floor(cy + r)) + 1):
                if self.tile(tx, ty) in SOLID:
                    return True
        return False

    def move(self, e, dx, dy, r, noclip=False):
        bx = by = False
        nx = e.x + dx if isinstance(e, Player) else e["x"] + dx
        ex, ey = (e.x, e.y) if isinstance(e, Player) else (e["x"], e["y"])
        nx = ex + dx
        if noclip or not self.box_hits(nx, ey, r):
            ex = nx
        elif dx:
            bx = True
        ny = ey + dy
        if noclip or not self.box_hits(ex, ny, r):
            ey = ny
        elif dy:
            by = True
        ex = min(max(ex, 0.2), W - 0.2)
        ey = min(max(ey, 0.2), H - 0.2)
        if isinstance(e, Player):
            e.x, e.y = ex, ey
        else:
            e["x"], e["y"] = ex, ey
        return bx or by

    def find_spawn(self):
        c = W // 2
        for rad in range(0, 40):
            for dx in range(-rad, rad + 1):
                for dy in range(-rad, rad + 1):
                    if max(abs(dx), abs(dy)) != rad:
                        continue
                    if self.tile(c + dx, c + dy) == GRASS:
                        return (c + dx + 0.5, c + dy + 0.5)
        return (c + 0.5, c + 0.5)

    def broadcast(self, obj):
        for p in list(self.players.values()):
            p.conn.send(obj)

    def say(self, text):
        self.broadcast({"t": "chat", "m": text})

    @staticmethod
    def hash_pw(salt, pw):
        return hashlib.pbkdf2_hmac("sha256", pw.encode(), salt.encode(), 60000).hex()

    def deny(self, c, why):
        c.send({"t": "denied", "why": why})

    def spawn_item(self, item, count, x, y, delay=0.0):
        self.items[self.new_id()] = {"item": item, "n": count, "x": x, "y": y,
                                     "born": time.time() + delay}

    def is_night(self):
        return (self.time % DAY_LEN) / DAY_LEN > 0.55

    def spawn_mob(self, kind, grass_only=False, near=None, rmin=14, rmax=30):
        for _ in range(30):
            if near:
                a = self.rng.random() * math.tau
                d = self.rng.uniform(rmin, rmax)
                x, y = near.x + math.cos(a) * d, near.y + math.sin(a) * d
            else:
                x, y = self.rng.uniform(3, W - 3), self.rng.uniform(3, H - 3)
            if not (2 < x < W - 2 and 2 < y < H - 2):
                continue
            t = self.tile(int(x), int(y))
            ok = t == GRASS if grass_only else t in (GRASS, SAND, CAVE)
            if ok:
                m = {"id": self.new_id(), "k": kind, "x": x, "y": y, "hp": MOBS[kind]["hp"],
                     "dx": 0.0, "dy": 0.0, "t": 0.0, "fuse": 0.0, "atk": 0.0,
                     "flee": 0.0, "fx": 0.0, "fy": 0.0, "fly": 0.0, "sh": [], "zp": False}
                self.mobs[m["id"]] = m
                return m
        return None

    # -- networking -----------------------------------------------------------
    def accept_loop(self):
        while self.running:
            try:
                s, _ = self.sock.accept()
            except OSError:
                break
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            s.settimeout(None)
            c = Conn(s)
            threading.Thread(target=self.reader, args=(c,), daemon=True).start()

    def reader(self, c):
        try:
            f = c.sock.makefile("rb")
            for line in f:
                if len(line) > 20000:
                    break
                try:
                    self.q.put((c, json.loads(line)))
                except ValueError:
                    pass
        except OSError:
            pass
        self.q.put((c, None))

    # -- main loop ------------------------------------------------------------
    def loop(self):
        last = time.time()
        n = 0
        while self.running:
            now = time.time()
            dt = min(now - last, 0.1)
            last = now
            try:
                self.tick(dt, now, n)
            except Exception:
                traceback.print_exc()
            n += 1
            time.sleep(max(0.0, TICK - (time.time() - now)))

    def tick(self, dt, now, n):
        self.time += dt
        while True:
            try:
                c, msg = self.q.get_nowait()
            except queue.Empty:
                break
            try:
                self.handle(c, msg, now)
            except Exception:
                traceback.print_exc()
        for p in list(self.players.values()):
            self.update_player(p, dt, now)
        self.update_mobs(dt, now)
        self.update_items(now)
        self.update_spawns(dt)
        if n % 2 == 0:
            self.send_states()

    # -- message handling -----------------------------------------------------
    def handle(self, c, msg, now):
        if msg is None:
            if c.player:
                self.remove_player(c.player, now)
            c.close()
            return
        t = msg.get("t")
        if t == "join":
            if c.player:
                return
            name = str(msg.get("name", "")).strip()[:16]
            pw = str(msg.get("pw", ""))[:64]
            confirm = str(msg.get("confirm", ""))[:64]
            if not name or not pw:
                return self.deny(c, "Enter a name and a password.")
            if len(name) < 2:
                return self.deny(c, "Name must be at least 2 characters.")
            if len(pw) < 4:
                return self.deny(c, "Password must be at least 4 characters.")
            if any(q.name == name for q in self.players.values()):
                return self.deny(c, f"{name} is already logged in.")
            acc = self.accounts.get(name)
            created = False
            if acc is None:
                # New account — require confirmation
                if not confirm:
                    return self.deny(c, "New account: type the same password again in Confirm.")
                if confirm != pw:
                    return self.deny(c, "Passwords do not match.")
                salt = os.urandom(8).hex()
                self.accounts[name] = {"salt": salt, "hash": self.hash_pw(salt, pw), "created": time.time()}
                created = True
                try:
                    SAVE_DIR.mkdir(exist_ok=True)
                    with open(ACCOUNTS_FILE, "w") as f:
                        json.dump(self.accounts, f, indent=2)
                except Exception:
                    pass
            elif not hmac.compare_digest(acc["hash"], self.hash_pw(acc["salt"], pw)):
                return self.deny(c, "Wrong password for this account.")
            p = Player(self.new_id(), name, c)
            c.player = p
            p.x, p.y = self.spawn
            sv = self.saved.get(name)
            if sv:
                p.inv = sv["inv"]
                p.glitch_got = sv.get("gg", False)
                p.hp = max(1, min(20, sv.get("hp", 20)))
                if "x" in sv and not self.solid_at(sv["x"], sv["y"]):
                    p.x, p.y = sv["x"], sv["y"]
            self.players[p.id] = p
            c.send({"t": "welcome", "id": p.id, "spawn": [p.x, p.y], "seed": self.seed,
                    "tiles": base64.b64encode(zlib.compress(bytes(self.tiles))).decode(),
                    "created": created})
            self.say(f"{name} {'created an account and ' if created else ''}joined the game")
            return
        p = c.player
        if not p or not p.alive:
            return
        if t == "inp":
            p.mx = max(-1.0, min(1.0, float(msg.get("dx", 0))))
            p.my = max(-1.0, min(1.0, float(msg.get("dy", 0))))
            p.sprint = bool(msg.get("sp"))
            if msg.get("dodge"):
                p.dodge_req = True
        elif t == "slot":
            i = int(msg.get("i", 0))
            if 0 <= i < 18 and i != p.slot:
                if p.mine_t and p.mine_prog > 0.5 and now - p.mine_last < 0.25:
                    p.haste = 3  # *** the Haste glitch: progress survives a tool swap ***
                    self.broadcast({"t": "fx", "k": "haste", "x": p.x, "y": p.y})
                else:
                    p.mine_prog = 0.0
                p.slot = i
        elif t == "swap":
            a, b = int(msg.get("a", 0)), int(msg.get("b", 0))
            if 0 <= a < 18 and 0 <= b < 18:
                p.inv[a], p.inv[b] = p.inv[b], p.inv[a]
        elif t == "mine":
            tgt = (int(msg["x"]), int(msg["y"]))
            if tgt != p.mine_t:
                p.mine_t = tgt
                p.mine_prog = 0.0
            p.mine_last = now
        elif t == "use":
            self.use(p, int(msg["x"]), int(msg["y"]))
        elif t == "attack":
            self.attack(p, int(msg.get("id", 0)), now)
        elif t == "drop":
            s = p.inv[p.slot]
            if s:
                p.undo_inv = [list(x) if x else None for x in p.inv]
                p.undo_t = now
                fx, fy = p.face
                self.spawn_item(s[0], s[1], p.x + fx * 1.1, p.y + fy * 1.1, delay=1.5)
                p.inv[p.slot] = None
        elif t == "craft":
            self.craft(p, int(msg.get("r", -1)))
        elif t == "cput":
            self.chest_put(p, now)
        elif t == "ctake":
            self.chest_take(p, int(msg.get("i", 0)))
        elif t == "cclose":
            p.open_chest, p.chest_cache = None, None
        elif t == "chat":
            text = str(msg.get("m", ""))[:120].strip()
            if text:
                self.say(f"<{p.name}> {text}")

    def remove_player(self, p, now):
        inv = p.inv
        if now - p.undo_t < 1.5 and p.undo_inv is not None:
            # *** Rollback dupe: leaving right after dropping/stashing restores the old inventory ***
            inv = p.undo_inv
        self.saved[p.name] = {"inv": inv, "gg": p.glitch_got, "x": p.x, "y": p.y, "hp": p.hp}
        self.players.pop(p.id, None)
        self.say(f"{p.name} left the game")

    # -- actions --------------------------------------------------------------
    def use(self, p, x, y):
        if not (0 <= x < W and 0 <= y < H):
            return
        if math.hypot(x + 0.5 - p.x, y + 0.5 - p.y) > 5.5:
            return
        tl = self.tile(x, y)
        held = p.inv[p.slot]
        if tl == CHEST:
            slots = self.chests.setdefault((x, y), [None] * 9)
            p.open_chest = (x, y)
            p.chest_cache = [list(s) if s else None for s in slots]
            p.conn.send({"t": "chest", "slots": slots, "x": x, "y": y})
            return
        if held and held[0] == "meat":
            if p.hp < 20:
                p.hp = min(20, p.hp + 4)
                held[1] -= 1
                if held[1] <= 0:
                    p.inv[p.slot] = None
            return

        # Bucket interactions (lavacasts!)
        if held:
            name = held[0]
            if name == "bucket":
                if tl == WATER:
                    self.set_tile(x, y, SAND if self.tile(x, y - 1) in (SAND, GRASS) else CAVE)
                    p.inv[p.slot] = ["water_bucket", 1]
                    return
                if tl == LAVA:
                    self.set_tile(x, y, CAVE)
                    p.inv[p.slot] = ["lava_bucket", 1]
                    return
            if name == "water_bucket":
                if tl in (SAND, GRASS, CAVE, LAVA):
                    if tl == LAVA:
                        # water + lava = obsidian
                        self.set_tile(x, y, OBSIDIAN)
                    else:
                        self.set_tile(x, y, WATER)
                    p.inv[p.slot] = ["bucket", 1]
                    return
            if name == "lava_bucket":
                if tl in (SAND, GRASS, CAVE, WATER):
                    if tl == WATER:
                        self.set_tile(x, y, OBSIDIAN)
                    else:
                        self.set_tile(x, y, LAVA)
                    p.inv[p.slot] = ["bucket", 1]
                    return

        # Normal placeable blocks
        if held and held[0] in PLACEABLE and held[0] not in ("lava_bucket",) and tl in (SAND, GRASS, CAVE):
            for q in list(self.players.values()) + list(self.mobs.values()):
                qx, qy = (q.x, q.y) if isinstance(q, Player) else (q["x"], q["y"])
                if abs(qx - (x + 0.5)) < 0.85 and abs(qy - (y + 0.5)) < 0.85:
                    return
            self.set_tile(x, y, PLACEABLE[held[0]])
            held[1] -= 1
            if held[1] <= 0:
                p.inv[p.slot] = None

    def craft(self, p, r):
        if not (0 <= r < len(RECIPES)):
            return
        res, cnt, ing, table = RECIPES[r]
        if table:
            near = False
            for tx in range(int(p.x) - 3, int(p.x) + 4):
                for ty in range(int(p.y) - 3, int(p.y) + 4):
                    if self.tile(tx, ty) == TABLE:
                        near = True
            if not near:
                p.conn.send({"t": "chat", "m": "You need a crafting table nearby."})
                return
        if any(inv_count(p.inv, k) < v for k, v in ing.items()):
            return
        for k, v in ing.items():
            inv_take(p.inv, k, v)
        left = inv_add(p.inv, res, cnt)
        if left:
            self.spawn_item(res, left, p.x, p.y, delay=1.0)

    def chest_put(self, p, now):
        if not p.open_chest or p.open_chest not in self.chests:
            return
        s = p.inv[p.slot]
        if not s:
            return
        p.undo_inv = [list(x) if x else None for x in p.inv]
        p.undo_t = now
        slots = self.chests[p.open_chest]
        if inv_add(slots, s[0], s[1]) == 0:
            p.inv[p.slot] = None
        p.chest_cache = [list(x) if x else None for x in slots]
        p.conn.send({"t": "chest", "slots": slots, "x": p.open_chest[0], "y": p.open_chest[1]})

    def chest_take(self, p, i):
        if not p.open_chest or not (0 <= i < 9):
            return
        real = self.chests.get(p.open_chest)
        # *** Stale-chest dupe: if the chest block vanished, the cached copy is still honoured ***
        src = real if real is not None else p.chest_cache
        if not src or not src[i]:
            return
        item, n = src[i]
        left = inv_add(p.inv, item, n)
        src[i] = [item, left] if left else None
        if real is not None:
            p.chest_cache = [list(x) if x else None for x in real]
        p.conn.send({"t": "chest", "slots": src, "x": p.open_chest[0], "y": p.open_chest[1]})

    def attack(self, p, tid, now):
        if now < p.atk_cd:
            return
        p.atk_cd = now + 0.35
        held = p.inv[p.slot]
        hname = held[0] if held else None
        dmg = damage_of(hname)
        m = self.mobs.get(tid)
        if m:
            if math.hypot(m["x"] - p.x, m["y"] - p.y) > 2.6:
                return
            ang = math.atan2(m["y"] - p.y, m["x"] - p.x)
            self.hurt_mob(m, dmg, p, ang)
            if m["k"] == "pig" and hname == "stick" and m["id"] in self.mobs:
                m["sh"] = [t for t in m["sh"] if now - t < 2.0] + [now]
                if len(m["sh"]) >= 3:
                    # *** Pig rocket: three stick whacks in two seconds launches the pig ***
                    m["fly"] = now + 1.6
                    m["fx"], m["fy"] = math.cos(ang) * 11, math.sin(ang) * 11
                    m["sh"] = []
                    self.broadcast({"t": "fx", "k": "launch", "x": m["x"], "y": m["y"]})
            return
        q = self.players.get(tid)
        if q and q is not p and q.alive and math.hypot(q.x - p.x, q.y - p.y) <= 2.6:
            self.hurt_player(q, dmg, p)

    def hurt_mob(self, m, dmg, by=None, ang=0.0):
        m["hp"] -= dmg
        self.move(m, math.cos(ang) * 0.45, math.sin(ang) * 0.45, MOBS[m["k"]]["r"])
        if not MOBS[m["k"]]["hostile"]:
            m["flee"] = time.time() + 3
            m["dx"], m["dy"] = math.cos(ang), math.sin(ang)
        if m["hp"] <= 0:
            self.kill_mob(m)

    def kill_mob(self, m):
        self.mobs.pop(m["id"], None)
        item, lo, hi = DROPS[m["k"]]
        n = 3 if m["zp"] else self.rng.randint(lo, hi)
        if m["zp"]:
            item = "meat"
        if n:
            self.spawn_item(item, n, m["x"], m["y"])

    def hurt_player(self, p, dmg, by=None):
        # Armor reduces damage
        defn = armor_defense(p.inv)
        reduced = max(0.5, dmg * (1.0 - min(0.75, defn * 0.08)))
        p.hp -= reduced
        if p.hp <= 0:
            self.kill_player(p, by)

    def kill_player(self, p, by=None):
        for s in p.inv:
            if s:
                self.spawn_item(s[0], s[1], p.x + self.rng.uniform(-.6, .6),
                                p.y + self.rng.uniform(-.6, .6), delay=1.0)
        p.inv = [None] * 18
        p.hp = 20
        p.x, p.y = self.spawn
        p.open_chest = p.chest_cache = None
        p.mine_t = None
        p.conn.send({"t": "cclose"})
        who = f" by {by.name}" if isinstance(by, Player) else ""
        self.say(f"{p.name} was slain{who}")

    def break_block(self, p, x, y, harvest):
        t = self.tile(x, y)
        if t == LAVA:
            return  # cannot break lava with tools; use bucket
        info = BLOCKS.get(t)
        if not info:
            return
        cx, cy = x + 0.5, y + 0.5
        if t == CHEST:
            for s in self.chests.pop((x, y), [None] * 9):
                if s:
                    self.spawn_item(s[0], s[1], cx, cy)
            # (note: players who still have this chest open keep their cached copy)
        if harvest and info[3]:
            self.spawn_item(info[3], 1, cx, cy)
        # what to leave behind
        if t in (STONE, COAL, IRON, DIAMOND, OBSIDIAN):
            self.set_tile(x, y, CAVE)
        else:
            self.set_tile(x, y, GRASS)
        if p.haste > 0:
            p.haste -= 1

    def explode(self, x, y):
        self.broadcast({"t": "fx", "k": "boom", "x": x, "y": y})
        R = 3.2
        for p in list(self.players.values()):
            d = math.hypot(p.x - x, p.y - y)
            if d < R:
                self.hurt_player(p, int(14 * (1 - d / R)) + 2)
        for m in list(self.mobs.values()):
            d = math.hypot(m["x"] - x, m["y"] - y)
            if d < R and m["id"] in self.mobs:
                if m["k"] == "zombie" and m["hp"] <= 15:
                    # *** Zombie pig: a zombie killed by a creeper is reborn as a pig ***
                    m.update(k="pig", zp=True, hp=10)
                    self.broadcast({"t": "fx", "k": "glitch", "x": m["x"], "y": m["y"]})
                else:
                    m["hp"] -= 15
                    if m["hp"] <= 0:
                        self.kill_mob(m)
        for iid, it in list(self.items.items()):
            if math.hypot(it["x"] - x, it["y"] - y) < R:
                if self.tile(int(it["x"]), int(it["y"])) == WATER:
                    # *** Splash dupe: items floating in water survive the blast... twice ***
                    self.spawn_item(it["item"], it["n"], it["x"] + 0.35, it["y"] + 0.2)
                else:
                    self.items.pop(iid, None)
        for tx in range(int(x) - 2, int(x) + 3):
            for ty in range(int(y) - 2, int(y) + 3):
                if math.hypot(tx + .5 - x, ty + .5 - y) <= 2.3:
                    t = self.tile(tx, ty)
                    if t in BLOCKS:
                        if t == CHEST:
                            self.chests.pop((tx, ty), None)
                        self.set_tile(tx, ty, CAVE if t in (STONE, COAL, IRON) else GRASS)

    # -- per tick updates -----------------------------------------------------
    def update_player(self, p, dt, now):
        if not p.alive:
            return
        mx, my = p.mx, p.my
        n = math.hypot(mx, my)
        if n > 0:
            mx, my = mx / n, my / n
            p.face = (mx, my)
        speed = 6.5 if p.sprint else 4.0
        vx, vy = mx * speed, my * speed
        if p.dodge_req and now >= p.dash_cd:
            p.dash_cd = now + 0.8
            p.dash_until = now + 0.15
            p.dash_dir = p.face
            p.dash_logged = False
        p.dodge_req = False
        dashing = now < p.dash_until
        if dashing:
            vx, vy = p.dash_dir[0] * 14, p.dash_dir[1] * 14
        embedded = self.solid_at(p.x, p.y)
        if embedded:
            vx, vy = vx * 0.6, vy * 0.6
        hit = self.move(p, vx * dt, vy * dt, 0.3, noclip=embedded)
        if dashing and hit and not p.dash_logged:
            p.dash_logged = True
            p.blocked = [t for t in p.blocked if now - t < 3.0] + [now]
            if len(p.blocked) >= 3:
                # *** Phase step: slam three dashes into a wall and you slip through it ***
                p.blocked = []
                p.x = min(max(p.x + p.dash_dir[0] * 2.4, 0.5), W - 0.5)
                p.y = min(max(p.y + p.dash_dir[1] * 2.4, 0.5), H - 0.5)
                self.broadcast({"t": "fx", "k": "glitch", "x": p.x, "y": p.y})
        if embedded and int(p.x) == 0 and int(p.y) == 0 and not p.glitch_got:
            p.glitch_got = True
            inv_add(p.inv, "glitch_pick", 1)
            self.say(f"{p.name} found the corner of the world and something found them back...")
        # chest range
        if p.open_chest and math.hypot(p.open_chest[0] + .5 - p.x, p.open_chest[1] + .5 - p.y) > 7:
            p.open_chest, p.chest_cache = None, None
            p.conn.send({"t": "cclose"})
        # mining
        if p.mine_t and now - p.mine_last < 0.2:
            x, y = p.mine_t
            t = self.tile(x, y)
            info = BLOCKS.get(t)
            if info and math.hypot(x + .5 - p.x, y + .5 - p.y) <= 4.8:
                hard, tool, req, _ = info
                held = p.inv[p.slot]
                hname = held[0] if held else None
                kind, tier = TOOLS.get(hname, (None, 0))
                if hname == "glitch_pick":
                    speed_m, harvest = 1000.0, True
                else:
                    speed_m = 1 + tier * 1.5 if kind == tool else 1.0
                    harvest = req == 0 or (kind == tool and tier >= req)
                    if req > 0 and kind != tool:
                        speed_m = 0.35
                if p.haste > 0:
                    speed_m *= 10
                p.mine_prog += dt * speed_m / hard
                if p.mine_prog >= 1:
                    p.mine_prog = 0.0
                    self.break_block(p, x, y, harvest)
            else:
                p.mine_prog = 0.0
        else:
            p.mine_t = None
            p.mine_prog = 0.0

        # Lava damage / fire
        tx, ty = int(p.x), int(p.y)
        if 0 <= tx < W and 0 <= ty < H and self.tile(tx, ty) == LAVA:
            p.fire_ticks = max(p.fire_ticks, 40)  # ~1.3s of burning
            if int(now * 4) % 2 == 0:  # periodic damage
                self.hurt_player(p, 2.0)
        if p.fire_ticks > 0:
            p.fire_ticks -= 1
            if p.fire_ticks % 10 == 0:
                self.hurt_player(p, 0.8)

    def update_mobs(self, dt, now):
        players = [p for p in self.players.values() if p.alive]
        day = not self.is_night()
        for m in list(self.mobs.values()):
            spec = MOBS[m["k"]]
            r = spec["r"]
            if now < m["fly"]:
                self.move(m, m["fx"] * dt, m["fy"] * dt, r, noclip=True)
                continue
            if m["fly"] and now >= m["fly"]:
                m["fly"] = 0.0
                m["hp"] -= 3
                if m["hp"] <= 0:
                    self.kill_mob(m)
                    continue
            near, nd = None, 1e9
            for p in players:
                d = math.hypot(p.x - m["x"], p.y - m["y"])
                if d < nd:
                    near, nd = p, d
            if spec["hostile"]:
                if near and nd < 15:
                    ang = math.atan2(near.y - m["y"], near.x - m["x"])
                    m["dx"], m["dy"] = math.cos(ang), math.sin(ang)
                    if m["k"] == "zombie":
                        if nd < 1.0 and now > m["atk"]:
                            m["atk"] = now + 1.0
                            self.hurt_player(near, 3, None)
                    else:
                        if nd < 2.3:
                            m["fuse"] += dt
                            m["dx"] = m["dy"] = 0
                            if m["fuse"] >= 1.5:
                                self.mobs.pop(m["id"], None)
                                self.explode(m["x"], m["y"])
                                continue
                        else:
                            m["fuse"] = max(0.0, m["fuse"] - dt * 2)
                else:
                    self.wander(m, dt)
                # sunlight: hostiles in the open burn away by day
                if day and self.tile(int(m["x"]), int(m["y"])) != CAVE and self.rng.random() < dt * 0.15:
                    self.mobs.pop(m["id"], None)
                    continue
            elif m["zp"] and near and nd < 12:
                if nd > 2.0:
                    ang = math.atan2(near.y - m["y"], near.x - m["x"])
                    m["dx"], m["dy"] = math.cos(ang), math.sin(ang)
                else:
                    m["dx"] = m["dy"] = 0
            elif now < m["flee"]:
                pass
            else:
                self.wander(m, dt)
            sp = spec["spd"] * (1.8 if now < m["flee"] else 1.0)
            self.move(m, m["dx"] * sp * dt, m["dy"] * sp * dt, r)

    def wander(self, m, dt):
        m["t"] -= dt
        if m["t"] <= 0:
            m["t"] = self.rng.uniform(1.0, 4.0)
            if self.rng.random() < 0.4:
                m["dx"] = m["dy"] = 0.0
            else:
                a = self.rng.random() * math.tau
                m["dx"], m["dy"] = math.cos(a) * .6, math.sin(a) * .6

    def update_items(self, now):
        players = [p for p in self.players.values() if p.alive]
        for iid, it in list(self.items.items()):
            if it["born"] and now - it["born"] > 300:
                self.items.pop(iid, None)
                continue
            if now < it["born"]:
                continue
            for p in players:
                if math.hypot(p.x - it["x"], p.y - it["y"]) < 0.9:
                    left = inv_add(p.inv, it["item"], it["n"])
                    if left:
                        it["n"] = left
                    else:
                        self.items.pop(iid, None)
                    break

    def update_spawns(self, dt):
        self.t_spawn += dt
        if self.t_spawn < 2.0:
            return
        self.t_spawn = 0.0
        players = list(self.players.values())
        if not players:
            return
        kinds = [m["k"] for m in self.mobs.values()]
        for kind, want in (("pig", 12), ("cow", 10), ("chicken", 10)):
            if kinds.count(kind) < want:
                self.spawn_mob(kind, grass_only=True, near=self.rng.choice(players), rmin=18, rmax=40)
        hostile = sum(1 for k in kinds if MOBS[k]["hostile"])
        if hostile < (18 if self.is_night() else 6):
            self.spawn_mob(self.rng.choice(("zombie", "zombie", "creeper")),
                           near=self.rng.choice(players))

    def send_states(self):
        plist = [[q.id, q.name, round(q.x, 2), round(q.y, 2), q.hp,
                  (q.inv[q.slot][0] if q.inv[q.slot] else "")] for q in self.players.values()]
        for p in list(self.players.values()):
            ms = [[m["id"], ("zpig" if m["zp"] else m["k"]), round(m["x"], 2), round(m["y"], 2),
                   m["hp"], 1 if m["fuse"] > 0 else 0]
                  for m in self.mobs.values() if abs(m["x"] - p.x) < 28 and abs(m["y"] - p.y) < 22]
            its = [[i, it["item"], round(it["x"], 2), round(it["y"], 2)]
                   for i, it in self.items.items() if abs(it["x"] - p.x) < 28 and abs(it["y"] - p.y) < 22]
            p.conn.send({"t": "s", "tm": round(self.time, 1), "p": plist, "m": ms, "i": its,
                         "y": {"inv": p.inv, "hp": p.hp, "slot": p.slot, "haste": p.haste,
                               "mp": round(p.mine_prog, 2) if p.mine_t else 0,
                               "x": round(p.x, 2), "y": round(p.y, 2)}})

    # -- lifecycle ------------------------------------------------------------
    def save(self):
        data = {"seed": self.seed, "tiles": bytes(self.tiles), "chests": self.chests,
                "players": self.saved, "time": self.time,
                "items": [dict(it) for it in self.items.values()]}
        for p in self.players.values():
            data["players"][p.name] = {"inv": p.inv, "gg": p.glitch_got, "x": p.x, "y": p.y, "hp": p.hp}
        with open(self.save_path, "wb") as f:
            pickle.dump(data, f)
        # keep accounts in a dedicated file so they survive world resets
        try:
            SAVE_DIR.mkdir(exist_ok=True)
            with open(ACCOUNTS_FILE, "w") as f:
                json.dump(self.accounts, f, indent=2)
        except Exception:
            pass

    def stop(self):
        now = time.time()
        for p in list(self.players.values()):
            self.remove_player(p, now)
        self.running = False
        try:
            self.sock.close()
        except OSError:
            pass
        self.thread.join(timeout=2)
        for p in list(self.players.values()):
            p.conn.close()
        try:
            self.save()
        except Exception:
            traceback.print_exc()


# ----------------------------------------------------------------------------
# Client networking
# ----------------------------------------------------------------------------
class Net:
    def __init__(self, host, port, name, pw, confirm=""):
        self.sock = socket.create_connection((host, port), timeout=5)
        self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self.sock.settimeout(None)
        self.inq = queue.Queue()
        self.alive = True
        self.lock = threading.Lock()
        threading.Thread(target=self.reader, daemon=True).start()
        self.send({"t": "join", "name": name, "pw": pw, "confirm": confirm})

    def reader(self):
        try:
            for line in self.sock.makefile("rb"):
                try:
                    self.inq.put(json.loads(line))
                except ValueError:
                    pass
        except OSError:
            pass
        self.alive = False
        self.inq.put({"t": "disconnected"})

    def send(self, obj):
        if not self.alive:
            return
        try:
            with self.lock:
                self.sock.sendall((json.dumps(obj, separators=(",", ":")) + "\n").encode())
        except OSError:
            self.alive = False

    def close(self):
        self.alive = False
        try:
            self.sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        try:
            self.sock.close()
        except OSError:
            pass


# ----------------------------------------------------------------------------
# Graphics helpers
# ----------------------------------------------------------------------------
LETTERS = {
    "C": ["01110", "10001", "10000", "10001", "01110"],
    "A": ["01110", "10001", "11111", "10001", "10001"],
    "V": ["10001", "10001", "10001", "01010", "00100"],
    "E": ["11111", "10000", "11110", "10000", "11111"],
    "R": ["11110", "10001", "11110", "10100", "10010"],
    "F": ["11111", "10000", "11110", "10000", "10000"],
    "T": ["11111", "00100", "00100", "00100", "00100"],
}
SPLASHES = [
    "Dig deeper!", "100% pure Python!", "Try sprinting into walls!", "Not a dupe, a feature!",
    "Pigs can't fly. Or can they?", "Chests are safe. Probably.", "Look past the edge of the world!",
    "Creepers hate water!", "Swap tools at the right moment!", "Zombies aren't what they seem!",
    "Don't log out in a hurry!", "Sticks are mightier than swords?",
]
ITEM_COL = {
    "wood": (120, 85, 45), "plank": (190, 150, 90), "stick": (150, 110, 60), "cobble": (130, 130, 130),
    "coal": (30, 30, 30), "iron": (210, 200, 190), "diamond": (80, 220, 255), "meat": (230, 120, 130),
    "chest": (150, 100, 40), "table": (170, 120, 60), "rotten_flesh": (110, 140, 70),
    "gunpowder": (90, 90, 95), "obsidian": (40, 20, 60), "bucket": (160, 160, 170),
    "water_bucket": (60, 120, 220), "lava_bucket": (240, 100, 30),
    "stone_helmet": (150, 150, 150), "stone_chestplate": (150, 150, 150),
    "stone_leggings": (150, 150, 150), "stone_boots": (150, 150, 150),
    "iron_helmet": (220, 220, 230), "iron_chestplate": (220, 220, 230),
    "iron_leggings": (220, 220, 230), "iron_boots": (220, 220, 230),
    "diamond_helmet": (80, 230, 255), "diamond_chestplate": (80, 230, 255),
    "diamond_leggings": (80, 230, 255), "diamond_boots": (80, 230, 255),
}
TIER_COL = {1: (170, 130, 75), 2: (140, 140, 140), 3: (225, 225, 235), 4: (80, 220, 255), 99: (200, 60, 230)}


def shadow_text(surf, font, s, pos, color=(255, 255, 255), center=False):
    img = font.render(s, True, color)
    sh = font.render(s, True, (30, 30, 30))
    r = img.get_rect()
    if center:
        r.center = pos
    else:
        r.topleft = pos
    surf.blit(sh, r.move(2, 2))
    surf.blit(img, r)


def make_textures():
    rnd = random.Random(11)
    tex = {}

    def mk(base, specks, n=18, variants=3, fn=None):
        out = []
        for _ in range(variants):
            s = pygame.Surface((TILE, TILE))
            s.fill(base)
            for _ in range(n):
                c = rnd.choice(specks)
                s.fill(c, (rnd.randrange(0, TILE - 3, 2), rnd.randrange(0, TILE - 3, 2),
                           rnd.choice((2, 4)), rnd.choice((2, 4))))
            if fn:
                fn(s)
            out.append(s)
        return out

    tex[WATER] = mk((44, 92, 205), [(60, 115, 225), (35, 78, 180)])
    tex[SAND] = mk((222, 206, 144), [(235, 220, 160), (205, 188, 126)])
    tex[GRASS] = mk((92, 158, 58), [(72, 138, 44), (112, 178, 74)], 26)
    tex[STONE] = mk((126, 126, 126), [(104, 104, 104), (144, 144, 144)], 24)
    tex[CAVE] = mk((66, 60, 58), [(50, 46, 44), (80, 74, 70)])
    tex[BEDROCK] = mk((38, 38, 38), [(20, 20, 20), (60, 60, 60)], 30)

    def ore(col):
        def f(s):
            for _ in range(5):
                s.fill(col, (rnd.randrange(3, TILE - 8, 2), rnd.randrange(3, TILE - 8, 2), 6, 6))
        return f
    tex[COAL] = mk((126, 126, 126), [(104, 104, 104)], 10, 3, ore((25, 25, 25)))
    tex[IRON] = mk((126, 126, 126), [(104, 104, 104)], 10, 3, ore((214, 172, 140)))
    tex[DIAMOND] = mk((126, 126, 126), [(104, 104, 104)], 10, 3, ore((80, 220, 255)))
    tex[LAVA] = mk((220, 80, 20), [(255, 140, 40), (180, 40, 10), (255, 200, 60)], 28)
    tex[OBSIDIAN] = mk((28, 18, 40), [(15, 8, 25), (50, 30, 70), (80, 50, 110)], 20)

    def planks(s):
        for y in range(0, TILE, 8):
            pygame.draw.line(s, (120, 88, 48), (0, y), (TILE, y), 2)
    tex[PLANKS] = mk((184, 144, 84), [(170, 130, 74), (196, 156, 96)], 8, 2, planks)

    def tree(s):
        pygame.draw.rect(s, (96, 66, 32), (13, 18, 7, 14))
        pygame.draw.circle(s, (34, 100, 34), (16, 13), 13)
        for _ in range(8):
            s.fill((52, 128, 48), (rnd.randrange(4, 24), rnd.randrange(2, 22), 4, 4))
    tex[TREE] = mk((92, 158, 58), [(72, 138, 44)], 16, 3, tree)

    def chest(s):
        pygame.draw.rect(s, (140, 92, 36), (3, 7, 26, 20))
        pygame.draw.rect(s, (90, 56, 20), (3, 7, 26, 20), 2)
        pygame.draw.line(s, (90, 56, 20), (3, 15), (29, 15), 2)
        pygame.draw.rect(s, (240, 210, 80), (14, 13, 4, 6))
    tex[CHEST] = mk((92, 158, 58), [(72, 138, 44)], 16, 1, chest)

    def table(s):
        pygame.draw.rect(s, (176, 124, 62), (2, 4, 28, 24))
        pygame.draw.rect(s, (90, 60, 30), (2, 4, 28, 24), 2)
        pygame.draw.line(s, (90, 60, 30), (16, 4), (16, 28), 2)
        pygame.draw.line(s, (90, 60, 30), (2, 16), (30, 16), 2)
    tex[TABLE] = mk((92, 158, 58), [(72, 138, 44)], 16, 1, table)
    return tex


def draw_item(surf, item, r, font=None, count=None):
    x, y, w, h = r
    if item in TOOLS:
        kind, tier = TOOLS[item]
        col = TIER_COL.get(tier, (200, 200, 200))
        if item == "glitch_pick":
            col = random.choice([(255, 0, 255), (0, 255, 255), (255, 255, 0)])
        hx, hy = x + 7, y + h - 7
        tx, ty = x + w - 9, y + 9
        pygame.draw.line(surf, (110, 76, 36), (hx, hy), (tx, ty), 4)
        if kind == "pick":
            pygame.draw.line(surf, col, (tx - 9, ty - 1), (tx + 1, ty + 9), 5)
        elif kind == "axe":
            pygame.draw.polygon(surf, col, [(tx - 8, ty - 4), (tx + 3, ty - 3), (tx + 4, ty + 6), (tx - 2, ty + 2)])
        else:
            pygame.draw.line(surf, col, (x + w - 8, y + 8), (x + 12, y + h - 12), 5)
            pygame.draw.line(surf, (110, 76, 36), (x + 8, y + h - 14), (x + 15, y + h - 7), 3)
    elif item in ARMOR:
        slot, _ = ARMOR[item]
        col = ITEM_COL.get(item, (180, 180, 200))
        # simple armor silhouette
        if slot == 0:  # helmet
            pygame.draw.ellipse(surf, col, (x + 8, y + 6, w - 16, h - 14))
            pygame.draw.rect(surf, col, (x + 10, y + 14, w - 20, 8))
        elif slot == 1:  # chest
            pygame.draw.rect(surf, col, (x + 8, y + 8, w - 16, h - 14))
            pygame.draw.rect(surf, (col[0]//2, col[1]//2, col[2]//2), (x + 12, y + 12, w - 24, h - 22))
        elif slot == 2:  # legs
            pygame.draw.rect(surf, col, (x + 9, y + 8, 6, h - 12))
            pygame.draw.rect(surf, col, (x + w - 15, y + 8, 6, h - 12))
        else:  # boots
            pygame.draw.rect(surf, col, (x + 7, y + h - 14, 8, 10))
            pygame.draw.rect(surf, col, (x + w - 15, y + h - 14, 8, 10))
    else:
        col = ITEM_COL.get(item, (200, 0, 200))
        if item == "stick":
            pygame.draw.line(surf, col, (x + 9, y + h - 9), (x + w - 9, y + 9), 4)
        elif "bucket" in item:
            # bucket shape
            pygame.draw.rect(surf, (140, 140, 150), (x + 10, y + 10, w - 20, h - 14), 2)
            pygame.draw.polygon(surf, col, [
                (x + 10, y + 14), (x + w - 10, y + 14),
                (x + w - 12, y + h - 8), (x + 12, y + h - 8)
            ])
            if item == "lava_bucket":
                pygame.draw.rect(surf, (255, 120, 30), (x + 13, y + 16, w - 26, 8))
            elif item == "water_bucket":
                pygame.draw.rect(surf, (50, 120, 230), (x + 13, y + 16, w - 26, 8))
        else:
            pygame.draw.rect(surf, col, (x + 8, y + 8, w - 16, h - 16))
            pygame.draw.rect(surf, (20, 20, 20), (x + 8, y + 8, w - 16, h - 16), 2)
    if count and count > 1 and font:
        img = font.render(str(count), True, (255, 255, 255))
        surf.blit(font.render(str(count), True, (0, 0, 0)), (x + w - img.get_width() - 1, y + h - img.get_height() + 1))
        surf.blit(img, (x + w - img.get_width() - 3, y + h - img.get_height() - 1))


class Button:
    def __init__(self, label, rect, action):
        self.label, self.rect, self.action = label, pygame.Rect(rect), action

    def draw(self, surf, font, mouse):
        hover = self.rect.collidepoint(mouse)
        # modern dark + cyan accent
        base = (40, 90, 140) if hover else (45, 50, 65)
        border = (80, 200, 255) if hover else (70, 80, 100)
        pygame.draw.rect(surf, (10, 12, 18), self.rect.inflate(6, 6), border_radius=8)
        pygame.draw.rect(surf, base, self.rect, border_radius=6)
        pygame.draw.rect(surf, border, self.rect, 2, border_radius=6)
        if hover:
            glow = pygame.Surface(self.rect.inflate(12, 12).size, pygame.SRCALPHA)
            pygame.draw.rect(glow, (80, 200, 255, 40), glow.get_rect(), border_radius=10)
            surf.blit(glow, self.rect.inflate(12, 12).topleft)
        shadow_text(surf, font, self.label, self.rect.center, (255, 255, 220) if hover else (220, 230, 240), True)


# ----------------------------------------------------------------------------
# The game application (menus + client)
# ----------------------------------------------------------------------------
class App:
    def __init__(self):
        pygame.init()
        pygame.display.set_caption("Cavecraft  •  enhanced")
        self.screen = pygame.display.set_mode((1200, 720))
        self.clock = pygame.time.Clock()
        self.font = pygame.font.Font(None, 26)
        self.small = pygame.font.Font(None, 20)
        self.big = pygame.font.Font(None, 36)
        self.tex = make_textures()
        self.dirt = self.make_dirt()
        self.state = "main"
        self.name = "Steve"
        self.pw = ""
        self.confirm = ""
        self.ip = f"127.0.0.1:{DEFAULT_PORT}"
        self.load_profile()
        self.focus = None
        self.error = ""
        self.info = ""
        self.splash = random.choice(SPLASHES)
        self.server = None
        self.net = None
        self.running = True
        self.particles = []  # menu particles
        self.reset_game()

    def load_profile(self):
        try:
            with open(PROFILE) as f:
                d = json.load(f)
            self.name = str(d.get("name", self.name))[:16]
            self.pw = str(d.get("pw", ""))[:32]
            self.ip = str(d.get("ip", self.ip))[:40]
        except (OSError, ValueError):
            pass

    def save_profile(self):
        try:
            SAVE_DIR.mkdir(exist_ok=True)
            with open(PROFILE, "w") as f:
                json.dump({"name": self.name, "pw": self.pw, "ip": self.ip}, f)
        except OSError:
            pass

    def make_dirt(self):
        s = pygame.Surface((64, 64))
        s.fill((88, 62, 40))
        r = random.Random(5)
        for _ in range(60):
            c = r.choice([(70, 48, 30), (104, 76, 50), (60, 42, 26)])
            s.fill(c, (r.randrange(0, 60, 4), r.randrange(0, 60, 4), 4, 4))
        return s

    def reset_game(self):
        self.tiles = None
        self.me = 0
        self.px = self.py = 0.0
        self.inv = [None] * 18
        self.hp = 20
        self.slot = 0
        self.haste = 0
        self.mine_prog = 0.0
        self.tm = 0.0
        self.ents = {}
        self.items = {}
        self.players = {}
        self.chat = []
        self.fx = []
        self.chest = None
        self.chest_pos = None
        self.show_craft = False
        self.chat_open = False
        self.chat_buf = ""
        self.debug = False
        self.last_send = self.last_mine = self.last_atk = 0.0
        self.glitch_until = 0.0
        self.mouse_prev = (False, False, False)

    # -- starting / stopping games ----------------------------------------------
    def start(self, mode):
        self.error = ""
        self.info = ""
        self.name = self.name.strip()
        if not self.name or not self.pw:
            self.error = "Enter a name and a password."
            return
        if len(self.name) < 2:
            self.error = "Name must be at least 2 characters."
            return
        if len(self.pw) < 4:
            self.error = "Password must be at least 4 characters."
            return
        self.save_profile()
        try:
            if mode in ("cont", "new"):
                self.server = Server("127.0.0.1", 0, new=(mode == "new"))
                self.net = Net("127.0.0.1", self.server.port, self.name, self.pw, self.confirm)
            elif mode == "host":
                self.server = Server("0.0.0.0", DEFAULT_PORT)
                self.net = Net("127.0.0.1", self.server.port, self.name, self.pw, self.confirm)
            elif mode == "join":
                host, _, port = self.ip.partition(":")
                self.net = Net(host or "127.0.0.1", int(port or DEFAULT_PORT), self.name, self.pw, self.confirm)
        except (OSError, ValueError) as e:
            self.error = f"Could not connect: {e}"
            self.stop_game()
            return
        self.reset_game()
        self.state = "loading"
        self.load_deadline = time.time() + 8

    def stop_game(self):
        if self.net:
            self.net.close()
            self.net = None
        if self.server:
            self.server.stop()
            self.server = None
        self.state = "main"
        self.reset_game()

    def lan_ip(self):
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("10.255.255.255", 1))
            ip = s.getsockname()[0]
            s.close()
            return ip
        except OSError:
            return "127.0.0.1"

    # -- network messages -------------------------------------------------------
    def pump(self):
        if not self.net:
            return
        while True:
            try:
                m = self.net.inq.get_nowait()
            except queue.Empty:
                break
            t = m.get("t")
            if t == "welcome":
                self.tiles = bytearray(zlib.decompress(base64.b64decode(m["tiles"])))
                self.me = m["id"]
                self.px, self.py = m["spawn"]
                self.state = "playing"
                if m.get("created"):
                    self.info = "Account created successfully!"
                    self.error = ""
            elif t == "s":
                self.tm = m["tm"]
                y = m["y"]
                self.inv, self.hp, self.slot, self.haste = y["inv"], y["hp"], y["slot"], y["haste"]
                self.mine_prog = y["mp"]
                self.tx, self.ty = y["x"], y["y"]
                self.sync(self.ents, {e[0]: e for e in m["m"]}, 2, 3)
                self.sync(self.players, {e[0]: e for e in m["p"] if e[0] != self.me}, 2, 3)
                self.items = {e[0]: e for e in m["i"]}
            elif t == "b":
                if self.tiles:
                    self.tiles[m["y"] * W + m["x"]] = m["v"]
            elif t == "chest":
                self.chest, self.chest_pos = m["slots"], (m["x"], m["y"])
            elif t == "cclose":
                self.chest = None
            elif t == "chat":
                self.chat.append((time.time(), m["m"]))
                self.chat = self.chat[-8:]
            elif t == "fx":
                self.fx.append([time.time(), m["k"], m["x"], m["y"]])
                if m["k"] == "glitch" and math.hypot(m["x"] - self.px, m["y"] - self.py) < 6:
                    self.glitch_until = time.time() + 0.6
            elif t == "denied":
                self.error = m.get("why", "Login refused")
                self.stop_game()
                return
            elif t == "disconnected":
                if self.state in ("playing", "paused", "loading"):
                    self.error = "Connection lost"
                    self.stop_game()
                return

    def sync(self, store, new, xi, yi):
        for k in list(store):
            if k not in new:
                del store[k]
        for k, e in new.items():
            d = store.get(k)
            if d is None:
                store[k] = {"d": e, "x": e[xi], "y": e[yi], "fx": 1}
            else:
                if e[xi] > d["x"] + 0.01:
                    d["fx"] = 1
                elif e[xi] < d["x"] - 0.01:
                    d["fx"] = -1
                d["d"] = e

    def smooth(self, dt):
        a = 1 - math.exp(-dt * 18)
        for store, xi, yi in ((self.ents, 2, 3), (self.players, 2, 3)):
            for d in store.values():
                d["x"] += (d["d"][xi] - d["x"]) * a
                d["y"] += (d["d"][yi] - d["y"]) * a
        if hasattr(self, "tx"):
            self.px += (self.tx - self.px) * a
            self.py += (self.ty - self.py) * a

    # -- helpers -------------------------------------------------------------------
    def tile_at(self, x, y):
        if self.tiles and 0 <= x < W and 0 <= y < H:
            return self.tiles[y * W + x]
        return BEDROCK

    def world_to_screen(self, x, y):
        sw, sh = self.screen.get_size()
        return (int((x - self.px) * TILE + sw / 2), int((y - self.py) * TILE + sh / 2))

    def screen_to_world(self, pos):
        sw, sh = self.screen.get_size()
        return ((pos[0] - sw / 2) / TILE + self.px, (pos[1] - sh / 2) / TILE + self.py)

    def hotbar_rect(self, i):
        sw, sh = self.screen.get_size()
        x0 = (sw - 9 * 46) // 2
        row = i // 9
        return pygame.Rect(x0 + (i % 9) * 46, sh - 54 - row * 48, 44, 44)

    def slot_at(self, pos):
        for i in range(18):
            if self.hotbar_rect(i).collidepoint(pos):
                return i
        return None

    def chest_rect(self, i):
        return pygame.Rect(20 + (i % 3) * 46, 150 + (i // 3) * 46, 44, 44)

    def craft_row(self, i):
        sw, sh = self.screen.get_size()
        return pygame.Rect(sw - 300, 20 + i * 38, 290, 36)

    def can_craft(self, r):
        res, cnt, ing, table = RECIPES[r]
        if any(inv_count(self.inv, k) < v for k, v in ing.items()):
            return False
        if table:
            for tx in range(int(self.px) - 3, int(self.px) + 4):
                for ty in range(int(self.py) - 3, int(self.py) + 4):
                    if self.tile_at(tx, ty) == TABLE:
                        return True
            return False
        return True

    def over_ui(self, pos):
        if self.slot_at(pos) is not None:
            return True
        if self.show_craft and pos[0] > self.screen.get_width() - 305:
            return True
        if self.chest is not None and pygame.Rect(14, 120, 160, 190).collidepoint(pos):
            return True
        return False

    # -- main loop ---------------------------------------------------------------
    def run(self):
        while self.running:
            dt = min(self.clock.tick(60) / 1000, 0.1)
            for e in pygame.event.get():
                self.handle_event(e)
            self.pump()
            if self.state == "loading" and time.time() > self.load_deadline:
                self.error = "Timed out waiting for the server"
                self.stop_game()
            if self.state in ("playing", "paused"):
                self.smooth(dt)
                if self.state == "playing":
                    self.send_input(dt)
                self.draw_game()
                if self.state == "paused":
                    self.draw_menu(overlay=True)
            else:
                self.draw_menu()
            pygame.display.flip()
        self.stop_game()
        pygame.quit()

    # -- events ------------------------------------------------------------------
    def handle_event(self, e):
        if e.type == pygame.QUIT:
            self.running = False
        elif self.state in ("main", "sp", "mp", "ctl", "paused"):
            self.menu_event(e)
        elif self.state == "playing":
            self.game_event(e)

    def menu_buttons(self):
        sw, sh = self.screen.get_size()
        cx = sw // 2
        bw, bh = 380, 46
        y = sh // 2 - 30
        defs = {
            "main": [("Singleplayer", "sp"), ("Multiplayer", "mp"), ("Controls", "ctl"), ("Quit Game", "quit")],
            "sp": [("Continue World", "cont"), ("Create New World", "new"), ("Back", "back")],
            "mp": [("Host World (LAN / online)", "host"), ("Join Server", "join"), ("Back", "back")],
            "ctl": [("Back", "back")],
            "paused": [("Back to Game", "resume"), ("Save & Quit to Title", "leave")],
        }.get(self.state, [])
        if self.state in ("sp", "mp"):
            y += 90 if self.state == "sp" else 180
        return [Button(l, (cx - bw // 2, y + i * (bh + 12), bw, bh), a) for i, (l, a) in enumerate(defs)]

    def field_rects(self):
        sw, sh = self.screen.get_size()
        cx = sw // 2
        r = {"name": pygame.Rect(cx - 190, sh // 2 - 140, 380, 36),
             "pw": pygame.Rect(cx - 190, sh // 2 - 80, 380, 36),
             "confirm": pygame.Rect(cx - 190, sh // 2 - 20, 380, 36)}
        if self.state == "mp":
            r["ip"] = pygame.Rect(cx - 190, sh // 2 + 40, 380, 36)
        return r

    def menu_event(self, e):
        if e.type == pygame.MOUSEBUTTONDOWN and e.button == 1:
            if self.state in ("sp", "mp"):
                self.focus = None
                for k, r in self.field_rects().items():
                    if r.collidepoint(e.pos):
                        self.focus = k
            for b in self.menu_buttons():
                if b.rect.collidepoint(e.pos):
                    self.menu_action(b.action)
                    break
        elif e.type == pygame.KEYDOWN:
            if e.key == pygame.K_ESCAPE:
                if self.state == "paused":
                    self.state = "playing"
                elif self.state != "main":
                    self.state = "main"
            elif self.focus:
                attr = self.focus
                v = getattr(self, attr)
                if e.key == pygame.K_BACKSPACE:
                    v = v[:-1]
                elif e.key == pygame.K_TAB:
                    keys = list(self.field_rects())
                    self.focus = keys[(keys.index(attr) + 1) % len(keys)] if attr in keys else "name"
                elif e.unicode and e.unicode.isprintable() and len(v) < {"name": 16, "pw": 32, "confirm": 32, "ip": 40}.get(attr, 32):
                    v += e.unicode
                setattr(self, attr, v)

    def menu_action(self, a):
        self.error = ""
        if a in ("sp", "mp", "ctl"):
            self.state = a
            self.focus = "name" if a in ("sp", "mp") else None
        elif a == "back":
            self.state = "main"
        elif a == "quit":
            self.running = False
        elif a in ("cont", "new", "host", "join"):
            self.name = self.name.strip()
            self.start(a)
        elif a == "resume":
            self.state = "playing"
        elif a == "leave":
            self.stop_game()

    def game_event(self, e):
        if e.type == pygame.KEYDOWN:
            if self.chat_open:
                if e.key == pygame.K_RETURN:
                    if self.chat_buf.strip():
                        self.net.send({"t": "chat", "m": self.chat_buf})
                    self.chat_open, self.chat_buf = False, ""
                elif e.key == pygame.K_ESCAPE:
                    self.chat_open, self.chat_buf = False, ""
                elif e.key == pygame.K_BACKSPACE:
                    self.chat_buf = self.chat_buf[:-1]
                elif e.unicode and e.unicode.isprintable() and len(self.chat_buf) < 100:
                    self.chat_buf += e.unicode
                return
            k = e.key
            if k == pygame.K_ESCAPE:
                if self.chest is not None:
                    self.close_chest()
                elif self.show_craft:
                    self.show_craft = False
                else:
                    self.state = "paused"
            elif k in (pygame.K_RETURN, pygame.K_t):
                self.chat_open = True
            elif k == pygame.K_c:
                self.show_craft = not self.show_craft
            elif k == pygame.K_q:
                self.net.send({"t": "drop"})
            elif k == pygame.K_F3:
                self.debug = not self.debug
            elif pygame.K_1 <= k <= pygame.K_9:
                self.net.send({"t": "slot", "i": k - pygame.K_1})
            elif k == pygame.K_e:
                self.net.send({"t": "slot", "i": (self.slot + 1) % 18})
        elif e.type == pygame.MOUSEWHEEL:
            self.net.send({"t": "slot", "i": (self.slot - e.y) % 18})
        elif e.type == pygame.MOUSEBUTTONDOWN:
            self.click(e)

    def close_chest(self):
        self.chest = None
        self.net.send({"t": "cclose"})

    def click(self, e):
        pos = e.pos
        if e.button == 1:
            i = self.slot_at(pos)
            if i is not None:
                if self.chest is not None:
                    self.net.send({"t": "slot", "i": i})
                    self.net.send({"t": "cput"})
                elif pygame.key.get_mods() & pygame.KMOD_SHIFT:
                    self.net.send({"t": "swap", "a": self.slot, "b": i})
                else:
                    self.net.send({"t": "slot", "i": i})
                return
            if self.chest is not None:
                for j in range(9):
                    if self.chest_rect(j).collidepoint(pos):
                        self.net.send({"t": "ctake", "i": j})
                        return
            if self.show_craft:
                for r in range(len(RECIPES)):
                    if self.craft_row(r).collidepoint(pos):
                        self.net.send({"t": "craft", "r": r})
                        return
        elif e.button == 3 and not self.over_ui(pos):
            wx, wy = self.screen_to_world(pos)
            self.net.send({"t": "use", "x": int(math.floor(wx)), "y": int(math.floor(wy))})

    def entity_at(self, wx, wy):
        best, bd = None, 0.75
        for k, d in list(self.ents.items()) + list(self.players.items()):
            dd = math.hypot(d["x"] - wx, d["y"] - wy)
            if dd < bd:
                best, bd = k, dd
        return best

    def send_input(self, dt):
        now = time.time()
        keys = pygame.key.get_pressed()
        mouse = pygame.mouse.get_pressed()
        mpos = pygame.mouse.get_pos()
        if not self.chat_open:
            dx = (keys[pygame.K_d] or keys[pygame.K_RIGHT]) - (keys[pygame.K_a] or keys[pygame.K_LEFT])
            dy = (keys[pygame.K_s] or keys[pygame.K_DOWN]) - (keys[pygame.K_w] or keys[pygame.K_UP])
            sp = keys[pygame.K_LSHIFT] or keys[pygame.K_RSHIFT]
            dodge = keys[pygame.K_SPACE]
        else:
            dx = dy = 0
            sp = dodge = False
        if now - self.last_send > 1 / 30:
            self.last_send = now
            msg = {"t": "inp", "dx": dx, "dy": dy, "sp": bool(sp)}
            if dodge and not getattr(self, "dodge_held", False):
                msg["dodge"] = 1
            self.dodge_held = bool(dodge)
            self.net.send(msg)
        if mouse[0] and not self.over_ui(mpos) and not self.chat_open:
            wx, wy = self.screen_to_world(mpos)
            tgt = self.entity_at(wx, wy)
            if tgt is not None:
                if now - self.last_atk > 0.35:
                    self.last_atk = now
                    self.net.send({"t": "attack", "id": tgt})
            elif now - self.last_mine > 1 / 30:
                self.last_mine = now
                self.net.send({"t": "mine", "x": int(math.floor(wx)), "y": int(math.floor(wy))})
        if self.chest is not None and self.chest_pos and \
                math.hypot(self.chest_pos[0] + .5 - self.px, self.chest_pos[1] + .5 - self.py) > 7:
            self.chest = None

    # -- drawing: menus ----------------------------------------------------------
    def draw_logo(self, cx, y):
        word = "CAVECRAFT"
        sw = self.screen.get_width()
        bs = max(6, min(14, int(sw * 0.62 / (len(word) * 6))))
        total = len(word) * 6 * bs - bs
        x0 = cx - total // 2
        for li, ch in enumerate(word):
            for ry, row in enumerate(LETTERS[ch]):
                for rx, c in enumerate(row):
                    if c == "1":
                        px = x0 + (li * 6 + rx) * bs
                        py = y + ry * bs
                        pygame.draw.rect(self.screen, (25, 25, 25), (px + 4, py + 4, bs, bs))
                for rx, c in enumerate(row):
                    if c == "1":
                        px = x0 + (li * 6 + rx) * bs
                        py = y + ry * bs
                        pygame.draw.rect(self.screen, (60, 60, 60), (px - 1, py - 1, bs + 2, bs + 2))
                        pygame.draw.rect(self.screen, (150, 150, 150), (px, py, bs, bs))
                        pygame.draw.rect(self.screen, (190, 190, 190), (px, py, bs, 3))
                        pygame.draw.rect(self.screen, (105, 105, 105), (px, py + bs - 3, bs, 3))
                        if (rx + ry + li) % 3 == 0:
                            self.screen.fill((120, 120, 120), (px + bs // 2, py + bs // 2, 3, 3))

    def draw_menu(self, overlay=False):
        s = self.screen
        sw, sh = s.get_size()
        if overlay:
            dim = pygame.Surface((sw, sh), pygame.SRCALPHA)
            dim.fill((0, 0, 0, 170))
            s.blit(dim, (0, 0))
        else:
            # cool dark gradient + floating particles
            for y in range(sh):
                t = y / sh
                c = (int(12 + 18 * t), int(14 + 22 * t), int(28 + 40 * t))
                pygame.draw.line(s, c, (0, y), (sw, y))
            # soft vignette
            vig = pygame.Surface((sw, sh), pygame.SRCALPHA)
            for i in range(80):
                a = int(90 * (1 - i / 80))
                pygame.draw.rect(vig, (0, 0, 0, a), (i, i, sw - 2 * i, sh - 2 * i), 1)
            s.blit(vig, (0, 0))
            # floating particles
            if not self.particles or random.random() < 0.08:
                self.particles.append({
                    "x": random.uniform(0, sw), "y": sh + 10,
                    "vy": random.uniform(-1.2, -0.4), "vx": random.uniform(-0.3, 0.3),
                    "s": random.uniform(2, 5), "a": random.randint(80, 180)
                })
            for p in self.particles[:]:
                p["x"] += p["vx"]
                p["y"] += p["vy"]
                p["a"] -= 0.4
                if p["a"] <= 0 or p["y"] < -10:
                    self.particles.remove(p)
                    continue
                col = (80, 180, 255, int(p["a"]))
                pygame.draw.circle(s, col, (int(p["x"]), int(p["y"])), int(p["s"]))
            self.draw_logo(sw // 2, 42)
            sp = self.big.render(self.splash, True, (120, 220, 255))
            k = 1 + 0.05 * math.sin(time.time() * 4)
            sp = pygame.transform.rotozoom(sp, 12, k)
            s.blit(sp, sp.get_rect(center=(sw // 2 + 310, 145)))
        mouse = pygame.mouse.get_pos()
        if self.state == "ctl":
            lines = ["WASD / Arrows  - move          Shift - sprint          Space - dodge roll",
                     "Hold Left Mouse - mine blocks / attack          Right Mouse - place / open chest / eat",
                     "1-9, Mouse wheel, E - pick slot          Shift+Click - swap slot          Q - drop",
                     "C - crafting (tools need a nearby Crafting Table)          T / Enter - chat",
                     "F3 - coordinates          Esc - menu",
                     "", "Nobody wrote down everything this game can do. Go find out."]
            for i, l in enumerate(lines):
                shadow_text(s, self.font, l, (sw // 2, 250 + i * 32), (200, 220, 240), True)
        if self.state in ("sp", "mp"):
            for k, r in self.field_rects().items():
                focused = self.focus == k
                pygame.draw.rect(s, (20, 25, 40), r.inflate(6, 6), border_radius=6)
                pygame.draw.rect(s, (30, 35, 55) if not focused else (40, 55, 80), r, border_radius=5)
                pygame.draw.rect(s, (80, 180, 255) if focused else (60, 70, 90), r, 2, border_radius=5)
                if k == "name":
                    txt = self.name
                    lab = "Account name"
                elif k == "pw":
                    txt = "•" * len(self.pw)
                    lab = "Password"
                elif k == "confirm":
                    txt = "•" * len(self.confirm)
                    lab = "Confirm password  (only needed for new accounts)"
                else:
                    txt = self.ip
                    lab = "Server address  (host:port)"
                shadow_text(s, self.small, lab, (r.x, r.y - 18), (160, 190, 220))
                if focused and int(time.time() * 2) % 2 == 0:
                    txt += "_"
                s.blit(self.font.render(txt, True, (230, 240, 255)), (r.x + 10, r.y + 8))
            if self.state == "mp":
                shadow_text(s, self.small, f"Hosting? Friends join with  {self.lan_ip()}:{DEFAULT_PORT}",
                            (sw // 2, sh // 2 + 100), (140, 200, 160), True)
            # helpful tip
            shadow_text(s, self.small, "First time using a name? Fill Confirm to create the account.",
                        (sw // 2, sh // 2 + 130 if self.state == "mp" else sh // 2 + 55), (140, 160, 180), True)
        if self.state == "paused":
            shadow_text(s, self.big, "Game paused", (sw // 2, sh // 2 - 80), (220, 230, 255), True)
        for b in self.menu_buttons():
            b.draw(s, self.font, mouse)
        if self.state == "loading":
            shadow_text(s, self.big, "Loading world...", (sw // 2, sh // 2), (180, 220, 255), True)
        if self.error:
            shadow_text(s, self.font, self.error, (sw // 2, sh - 55), (255, 100, 100), True)
        if self.info:
            shadow_text(s, self.font, self.info, (sw // 2, sh - 55), (100, 255, 160), True)
        if not overlay:
            shadow_text(s, self.small, "Cavecraft  •  enhanced", (8, sh - 22), (140, 160, 180))
        if self.state == "loading":
            self.draw_loading()

    def draw_loading(self):
        pass

    # -- drawing: game -----------------------------------------------------------
    def draw_game(self):
        s = self.screen
        sw, sh = s.get_size()
        s.fill((18, 22, 32))
        x0 = int(math.floor(self.px - sw / 2 / TILE)) - 1
        x1 = int(math.floor(self.px + sw / 2 / TILE)) + 2
        y0 = int(math.floor(self.py - sh / 2 / TILE)) - 1
        y1 = int(math.floor(self.py + sh / 2 / TILE)) + 2
        for ty in range(y0, y1):
            for tx in range(x0, x1):
                t = self.tile_at(tx, ty)
                v = self.tex[t][(tx * 7 + ty * 13) % len(self.tex[t])]
                sx, sy = self.world_to_screen(tx, ty)
                s.blit(v, (sx, sy))
                # subtle 3D edge highlight + shadow for volumetric feel
                if t not in (WATER, CAVE):
                    pygame.draw.line(s, (255, 255, 255, 40), (sx, sy), (sx + TILE - 1, sy), 1)
                    pygame.draw.line(s, (255, 255, 255, 25), (sx, sy), (sx, sy + TILE - 1), 1)
                    pygame.draw.line(s, (0, 0, 0, 50), (sx, sy + TILE - 1), (sx + TILE, sy + TILE - 1), 1)
                    pygame.draw.line(s, (0, 0, 0, 40), (sx + TILE - 1, sy), (sx + TILE - 1, sy + TILE), 1)
        # mining progress
        mx, my = pygame.mouse.get_pos()
        if self.mine_prog > 0:
            wx, wy = self.screen_to_world((mx, my))
            sx, sy = self.world_to_screen(math.floor(wx), math.floor(wy))
            pygame.draw.rect(s, (0, 0, 0), (sx, sy + TILE - 6, TILE, 6))
            pygame.draw.rect(s, (255, 230, 80), (sx + 1, sy + TILE - 5, int((TILE - 2) * self.mine_prog), 4))
        for d in self.items.values():
            sx, sy = self.world_to_screen(d[2], d[3])
            bob = int(math.sin(time.time() * 4 + d[0]) * 3)
            # soft drop shadow
            pygame.draw.ellipse(s, (0, 0, 0, 80), (sx - 10, sy + 6, 20, 8))
            draw_item(s, d[1], (sx - 12, sy - 12 + bob, 24, 24))
        for d in self.ents.values():
            self.draw_mob(d)
        for d in self.players.values():
            self.draw_person(d["x"], d["y"], d["d"][0], d["d"][1], d["d"][5])
        self.draw_person(self.px, self.py, self.me, "", self.inv[self.slot][0] if self.inv[self.slot] else "")
        self.draw_fx()
        self.draw_night()
        self.draw_hud()

    def draw_person(self, x, y, pid, name, held):
        sx, sy = self.world_to_screen(x, y)
        s = self.screen
        # soft ground shadow for depth
        pygame.draw.ellipse(s, (0, 0, 0, 90), (sx - 12, sy + 8, 24, 10))
        shirts = [(60, 110, 200), (200, 70, 70), (70, 170, 90), (190, 150, 40), (150, 80, 180), (60, 170, 170)]
        pygame.draw.rect(s, (50, 60, 160), (sx - 8, sy + 2, 16, 12))
        pygame.draw.rect(s, shirts[pid % len(shirts)], (sx - 9, sy - 9, 18, 13))
        pygame.draw.rect(s, (222, 180, 140), (sx - 7, sy - 18, 14, 11))
        pygame.draw.rect(s, (80, 50, 30), (sx - 7, sy - 18, 14, 4))
        if held:
            draw_item(s, held, (sx + 4, sy - 12, 20, 20))
        if name:
            img = self.small.render(name, True, (255, 255, 255))
            s.blit(img, (sx - img.get_width() // 2, sy - 34))

    def draw_mob(self, d):
        sx, sy = self.world_to_screen(d["x"], d["y"])
        k = d["d"][1]
        s = self.screen
        f = d["fx"]
        flash = d["d"][5] and int(time.time() * 10) % 2 == 0
        # soft ground shadow
        pygame.draw.ellipse(s, (0, 0, 0, 80), (sx - 12, sy + 6, 24, 9))
        if k in ("pig", "zpig"):
            body = (110, 190, 100) if k == "zpig" else (240, 160, 170)
            pygame.draw.rect(s, body, (sx - 11, sy - 6, 22, 13))
            pygame.draw.rect(s, body, (sx + (5 if f > 0 else -15), sy - 8, 10, 10))
            pygame.draw.rect(s, (200, 110, 120), (sx + (11 if f > 0 else -15), sy - 4, 4, 5))
            pygame.draw.rect(s, (30, 30, 30), (sx + (7 if f > 0 else -11), sy - 6, 2, 2))
        elif k == "cow":
            pygame.draw.rect(s, (90, 62, 40), (sx - 13, sy - 8, 26, 16))
            pygame.draw.rect(s, (235, 235, 235), (sx - 4, sy - 8, 8, 9))
            pygame.draw.rect(s, (110, 80, 55), (sx + (9 if f > 0 else -17), sy - 10, 8, 10))
        elif k == "chicken":
            pygame.draw.rect(s, (245, 245, 245), (sx - 6, sy - 5, 12, 10))
            pygame.draw.rect(s, (230, 60, 50), (sx + (3 if f > 0 else -7), sy - 8, 4, 4))
            pygame.draw.rect(s, (240, 190, 40), (sx + (6 if f > 0 else -9), sy - 4, 3, 3))
        elif k == "zombie":
            pygame.draw.rect(s, (40, 50, 130), (sx - 8, sy + 2, 16, 12))
            pygame.draw.rect(s, (60, 120, 160), (sx - 9, sy - 9, 18, 13))
            pygame.draw.rect(s, (80, 150, 80), (sx - 7, sy - 18, 14, 11))
            pygame.draw.rect(s, (20, 40, 20), (sx - 4, sy - 14, 3, 3))
            pygame.draw.rect(s, (20, 40, 20), (sx + 2, sy - 14, 3, 3))
        elif k == "creeper":
            col = (250, 250, 250) if flash else (60, 170, 60)
            pygame.draw.rect(s, col, (sx - 8, sy - 14, 16, 28))
            pygame.draw.rect(s, (15, 40, 15), (sx - 5, sy - 10, 4, 4))
            pygame.draw.rect(s, (15, 40, 15), (sx + 1, sy - 10, 4, 4))
            pygame.draw.rect(s, (15, 40, 15), (sx - 2, sy - 5, 4, 8))
        hp, mx = d["d"][4], MOBS.get("pig" if k == "zpig" else k, {"hp": 10})["hp"]
        if hp < mx:
            pygame.draw.rect(s, (60, 0, 0), (sx - 12, sy - 26, 24, 3))
            pygame.draw.rect(s, (230, 40, 40), (sx - 12, sy - 26, int(24 * max(0, hp) / mx), 3))

    def draw_fx(self):
        now = time.time()
        self.fx = [f for f in self.fx if now - f[0] < 1.0]
        for t0, k, x, y in self.fx:
            a = now - t0
            sx, sy = self.world_to_screen(x, y)
            if k == "boom":
                pygame.draw.circle(self.screen, (255, 160, 40), (sx, sy), int(20 + a * 90), 4)
                pygame.draw.circle(self.screen, (255, 240, 120), (sx, sy), int(10 + a * 60), 3)
            elif k == "launch":
                for i in range(6):
                    ang = i * 1.05 + a * 6
                    pygame.draw.circle(self.screen, (255, 240, 100), (int(sx + math.cos(ang) * 20 * (1 + a)), int(sy + math.sin(ang) * 20 * (1 + a))), 3)
            elif k == "haste":
                for i in range(5):
                    pygame.draw.line(self.screen, (120, 255, 255), (sx - 20 + i * 10, sy + 10), (sx - 20 + i * 10, sy - 20 - a * 20), 2)
            elif k == "glitch":
                for _ in range(10):
                    c = random.choice([(255, 0, 255), (0, 255, 255), (255, 255, 0)])
                    self.screen.fill(c, (sx + random.randint(-40, 40), sy + random.randint(-30, 30), random.randint(4, 20), 3))
        if time.time() < self.glitch_until:
            sw, sh = self.screen.get_size()
            for _ in range(14):
                c = random.choice([(255, 0, 255), (0, 255, 255), (255, 255, 0)])
                s = pygame.Surface((sw, random.randint(3, 14)), pygame.SRCALPHA)
                s.fill((*c, 70))
                self.screen.blit(s, (random.randint(-25, 25), random.randint(0, sh)))

    def draw_night(self):
        ph = (self.tm % DAY_LEN) / DAY_LEN
        if ph < 0.5:
            a = 0
        elif ph < 0.6:
            a = (ph - 0.5) / 0.1
        elif ph < 0.92:
            a = 1.0
        else:
            a = (1 - ph) / 0.08
        alpha = int(160 * a)
        if self.tile_at(int(self.px), int(self.py)) == CAVE:
            alpha = min(220, alpha + 80)
        if alpha > 0:
            sw, sh = self.screen.get_size()
            ov = pygame.Surface((sw, sh), pygame.SRCALPHA)
            # cooler blue-purple night tint
            ov.fill((8, 6, 40, alpha))
            self.screen.blit(ov, (0, 0))
            # subtle vignette at night
            if a > 0.3:
                vig = pygame.Surface((sw, sh), pygame.SRCALPHA)
                for i in range(60):
                    aa = int(50 * a * (1 - i / 60))
                    pygame.draw.rect(vig, (0, 0, 0, aa), (i, i, sw - 2 * i, sh - 2 * i), 1)
                self.screen.blit(vig, (0, 0))

    def draw_hud(self):
        s = self.screen
        sw, sh = s.get_size()
        # hearts
        for i in range(10):
            x, y = (sw - 9 * 46) // 2 + i * 22, sh - 54 - 48 - 26
            full = self.hp >= (i + 1) * 2
            half = self.hp == i * 2 + 1
            pygame.draw.rect(s, (40, 0, 0), (x, y, 18, 16))
            if full:
                pygame.draw.rect(s, (230, 30, 40), (x + 2, y + 2, 14, 12))
            elif half:
                pygame.draw.rect(s, (230, 30, 40), (x + 2, y + 2, 7, 12))
        if self.haste:
            shadow_text(s, self.small, f"Haste x{self.haste}", ((sw - 9 * 46) // 2 + 230, sh - 54 - 48 - 22), (120, 255, 255))
        # slots - modern dark + cyan select
        for i in range(18):
            r = self.hotbar_rect(i)
            pygame.draw.rect(s, (18, 22, 32), r.inflate(4, 4), border_radius=4)
            pygame.draw.rect(s, (35, 40, 55), r, border_radius=3)
            if i == self.slot:
                pygame.draw.rect(s, (80, 200, 255), r, 2, border_radius=3)
            else:
                pygame.draw.rect(s, (70, 80, 100), r, 1, border_radius=3)
            if self.inv[i]:
                draw_item(s, self.inv[i][0], r, self.small, self.inv[i][1])
        mp = pygame.mouse.get_pos()
        i = self.slot_at(mp)
        if i is not None and self.inv[i]:
            shadow_text(s, self.small, pretty(self.inv[i][0]), (mp[0] + 12, mp[1] - 22))
        elif self.inv[self.slot]:
            shadow_text(s, self.small, pretty(self.inv[self.slot][0]), (sw // 2, sh - 160), center=True)
        # chest panel
        if self.chest is not None:
            pygame.draw.rect(s, (60, 45, 25), (14, 120, 160, 190))
            pygame.draw.rect(s, (20, 20, 20), (14, 120, 160, 190), 3)
            shadow_text(s, self.font, "Chest", (24, 126))
            for j in range(9):
                r = self.chest_rect(j)
                pygame.draw.rect(s, (30, 30, 30), r)
                pygame.draw.rect(s, (110, 110, 110), r, 2)
                if self.chest[j]:
                    draw_item(s, self.chest[j][0], r, self.small, self.chest[j][1])
            shadow_text(s, self.small, "click a chest slot: take", (22, 292))
            shadow_text(s, self.small, "click an inventory slot: store", (22, 308 - 4 + 8))
        # crafting
        if self.show_craft:
            for i, (res, cnt, ing, table) in enumerate(RECIPES):
                r = self.craft_row(i)
                ok = self.can_craft(i)
                pygame.draw.rect(s, (55, 55, 60) if ok else (35, 35, 38), r)
                pygame.draw.rect(s, (200, 200, 120) if ok else (80, 80, 80), r, 2)
                draw_item(s, res, (r.x + 2, r.y + 2, 32, 32), self.small, cnt if cnt > 1 else None)
                col = (255, 255, 255) if ok else (130, 130, 130)
                s.blit(self.small.render(pretty(res), True, col), (r.x + 40, r.y + 3))
                need = ", ".join(f"{v} {pretty(k)}" for k, v in ing.items()) + ("  [table]" if table else "")
                s.blit(self.small.render(need, True, col if ok else (110, 110, 110)), (r.x + 40, r.y + 19))
        # chat
        now = time.time()
        y = sh - 200
        for t0, line in reversed(self.chat):
            if now - t0 < 9 or self.chat_open:
                y -= 22
                bg = pygame.Surface((560, 22), pygame.SRCALPHA)
                bg.fill((0, 0, 0, 110))
                s.blit(bg, (8, y))
                s.blit(self.small.render(line, True, (255, 255, 255)), (14, y + 3))
        if self.chat_open:
            pygame.draw.rect(s, (0, 0, 0), (8, sh - 190, 560, 26))
            txt = self.chat_buf + ("_" if int(now * 2) % 2 == 0 else "")
            s.blit(self.font.render("> " + txt, True, (255, 255, 255)), (14, sh - 187))
        if self.debug:
            shadow_text(s, self.small, f"Cavecraft  x={self.px:.1f} y={self.py:.1f}  tile={self.tile_at(int(self.px), int(self.py))}  day={self.tm % DAY_LEN:.0f}/{int(DAY_LEN)}  fps={self.clock.get_fps():.0f}", (8, 8))
        if self.hp <= 6:
            ov = pygame.Surface((sw, sh), pygame.SRCALPHA)
            pygame.draw.rect(ov, (200, 0, 0, 60), (0, 0, sw, sh), 18)
            s.blit(ov, (0, 0))


# ----------------------------------------------------------------------------
def main():
    if "--server" in sys.argv:
        i = sys.argv.index("--server")
        port = int(sys.argv[i + 1]) if len(sys.argv) > i + 1 else DEFAULT_PORT
        srv = Server("0.0.0.0", port)
        print(f"Cavecraft server running on port {srv.port} (seed {srv.seed}). Ctrl+C to stop.")
        try:
            while True:
                time.sleep(30)
                srv.save()
        except KeyboardInterrupt:
            srv.stop()
        return
    if pygame is None:
        print("Cavecraft needs pygame:  pip install pygame")
        return
    App().run()


if __name__ == "__main__":
    main()
