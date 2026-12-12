# Cavecraft (Enhanced 2.5D)

A small Minecraft-inspired sandbox in Python + pygame.

## What's new in this version
- **Diamonds!** Rare diamond ore in deep caves and high mountains. Craft diamond tools and full diamond armor.
- **Armor system**: Stone, Iron and Diamond helmets, chestplates, leggings and boots. Wearing armor (just keep the pieces in your inventory) reduces damage taken.
- **Lava & Buckets**: 
  - Craft an empty **bucket** from 3 iron.
  - Right-click water or lava with an empty bucket to pick it up.
  - Place water or lava with the filled buckets.
  - Water + Lava = **Obsidian** (very hard, needs diamond pick).
  - Perfect for **lavacasts** and defensive lava moats!
- **Obsidian**: Extremely tough block created by mixing water and lava.
- Improved world generation with lava lakes deep underground and diamond veins.
- Stronger "3D-ish" feel with existing bevels + new glowing lava/diamond visuals.
- More recipes, better item icons (armor silhouettes, bucket shapes).

> Note: This remains a polished top-down 2D game with strong depth cues. A true real-time 3D rewrite would require a completely different engine (OpenGL / modern 3D framework) and would break multiplayer, saving, and the current feature set. The enhancements here give the biggest gameplay jump while keeping everything working.

## Run
```
pip install pygame
python cavecraft.py
```
Dedicated server (no window): `python cavecraft.py --server 25565`

## Multiplayer
- **Host**: Multiplayer → *Host World*. The menu shows the address to share (default port 25565; forward it on your router for internet play).
- **Join**: Multiplayer → type `host:port` → *Join Server*.
- Singleplayer runs the same server locally, so every rule is identical.

## Controls
| Key | Action |
|---|---|
| WASD / arrows | move |
| Shift | sprint |
| Space | dodge roll |
| Hold left mouse | mine blocks / attack mobs and players |
| Right mouse | place block / open chest / eat meat / use bucket |
| 1-9, wheel, E | choose slot (18 slots, two rows) |
| Shift+click | swap slot with the selected slot |
| Q | drop stack |
| C | crafting panel (tools & armor need a Crafting Table within 3 tiles) |
| T / Enter | chat |
| F3 | coordinates |

## Content
- Random world every time (water, beaches, forests, mountains, caves, coal, iron, **diamonds**, **lava lakes**).
- Day/night cycle; zombies and creepers come out at night and live in caves.
- Pigs, cows, chickens. Wood / stone / iron / **diamond** pickaxes, axes and swords.
- Full **armor** sets (stone → iron → diamond).
- **Buckets**, water & lava placement, obsidian creation.
- World, chests and inventories are saved in `saves/`.

Nobody wrote down everything the game can do. Go find out.

## Accounts
- Pick an account name and a password.  
  **New name** → also fill the Confirm field (must match). Account is created and saved.
- Existing name → just enter the correct password.
- Your inventory, position, health and secrets you've unlocked are saved to the account.

## Tips for lavacasts & defense
1. Craft buckets early (3 iron).
2. Find lava lakes deep in caves or high mountain caves.
3. Scoop lava → place it strategically to block mobs or create traps.
4. Pour water on lava (or lava on water) to create instant obsidian walls.
5. Diamond pick is required to mine obsidian later.

Have fun mining, crafting, and casting lava!
