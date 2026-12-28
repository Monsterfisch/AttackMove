--[[
  Shift-click on an enemy with troops that shoot and can walk: they go as near as they need to
  shoot at it, and shoot at whatever enemy soldier comes into range on the way first.

  The game only shows the attack cursor on enemies within range; further away the click is a move.
  With Shift held the cursor's range check lets them through, the click gives the game's own attack
  order, and this module remembers the group. Twice a second it then looks at each such group and
  gives it ordinary player orders (a move, an attack), through the same command queue as the
  mouse - so a multiplayer game stays the same for everyone. Any other click on the map with the
  group selected ends it, and so does stopping the group.
]]

local M = {}

local rd32, rd16 = core.readInteger, core.readSmallInteger

local MOVABLE = { [22] = 1, [23] = 7, [70] = 1, [72] = 0x21, [74] = 1, [76] = 0x22, [39] = 2, [77] = 0x25 }
local SIEGE_KEYS = { [39] = "catapult", [77] = "fire_ballista" }
-- Enemies worth stopping for: soldiers, engineers, ladders, the lord and siege engines.
local FIGHTERS = { [37] = true, [55] = true }
for kind = 22, 30 do FIGHTERS[kind] = true end
for kind = 39, 41 do FIGHTERS[kind] = true end
for kind = 58, 61 do FIGHTERS[kind] = true end
for kind = 70, 77 do FIGHTERS[kind] = true end

local EVERY = 20              -- ticks between two looks (40 a second at normal speed)
local ORDER_TICKS = 60        -- how long an order may take to show (command delay)
local ENGAGE_TICKS = 160      -- a target nobody has aimed at by then is left out
local NEAR, STAND = 0.9, { 0.8, 0.65, 0.5 }   -- parts of the range: near enough; where to stop
local STRAY = 5               -- tiles a target may move before the group is sent after it again
local MAP_SIZE, UNIT_SIZE, BUILDING_SIZE = 400, 0x490, 0x32C
local STATE_MOVING, STATE_WALKING = 0x65, 1
local ATTACK_UNIT, ATTACK_BUILDING = 4, 9

local U = { STATE = 0x8C, TYPE = 0x8E, OWNER = 0x96, UID = 0x98, AIM = 0xA0, X = 0xC4, Y = 0xC6, TILE = 0xD4,
  DYING = 0x2A0, ACTION = 0x2C0, GROUP = 0x2D8, SHOOT = 0x344 }
local B = { STATE = 0xD0, UID = 0xD8, X = 0xEE, Y = 0xF0, SIZE = 0xF8 }
local GROUP_UID = 0x34

local AOB_UNIT_RANGE = "0F AF D1 8B C8 0F AF C8 03 D1 3B D5 0F 8F"
local AOB_BUILDING_RANGE = "3B D6 7F 36 B8 01 00 00 00 89 44 24 18 A3"
local AOB_ORDER = "A1 ? ? ? ? 83 F8 F6 75 35 39 7C 24 20"
local AOB_ORDER_UNIT = "83 F8 0A 75 6A A1 ? ? ? ? 3B C7 74 43 8B 0D"
local AOB_ORDER_BUILDING = "8B 3D ? ? ? ? 8B 15 ? ? ? ? 8B F7 69 F6 2C 03 00 00 8B 8E"
local AOB_TEAMS = "8B 0C 85 ? ? ? ? 8B 44 24 30 3B 0C 85 ? ? ? ?"
local AOB_XBOW_RANGE = "83 FB 17 75 0B 8B 0D ? ? ? ? 0F AF C9 EB 44 83 FB 46"
local AOB_TILE_ROWS = "8D 14 40 8B 1C 95 ? ? ? ? 50 03 D9"
local ROW_EDGE = -8   -- a row's first column, 8 bytes before its "first tile minus first column"
-- The Stop button: mov edx, [current group] / push 31 (stop) / push edx / ... / call
local AOB_STOP = "8B 15 ? ? ? ? 6A 1F 52 B9 ? ? ? ? E8 ? ? ? ? 5E 5F C3"

-- The range check of the cursor over an enemy unit / building, let through while Shift is held.
local UNIT_CURSOR = [[
cmp edx,ebp
jle near_enough
cmp dword [SHIFT],0
je too_far
push eax
movzx eax,word [esi+U_TYPE]
cmp byte [KINDS+eax],1
pop eax
je near_enough
too_far:
jmp FAR_AWAY
near_enough:
jmp RESUME
]]
local BUILDING_CURSOR = [[
cmp edx,esi
jle near_enough
cmp esi,-1
je too_far
cmp dword [SHIFT],0
je too_far
movzx eax,word [ebp+U_TYPE]
cmp byte [KINDS+eax],1
je near_enough
too_far:
jmp FAR_AWAY
near_enough:
mov eax,1
jmp RESUME
]]
local CLICK = [[
pushad
call PAD
popad
ORIGINAL
jmp RESUME
]]
local STOP = [[
cmp dword [ACTIVE],0
je stop_done
pushad
call PAD
popad
stop_done:
ORIGINAL
jmp RESUME
]]
-- Once per living group and tick; lua only while a group is on its way and a look is due.
local TICK = [[
cmp dword [ACTIVE],0
je quiet
push eax
mov eax,[TICKS]
sub eax,[LAST_LOOK]
cmp eax,EVERY
pop eax
jb quiet
pushad
mov eax,[TICKS]
mov [LAST_LOOK],eax
call PAD
popad
quiet:
ORIGINAL
jmp RESUME
]]

-- env: scan, expectBytes, readOperand, readCallTarget, originalBytes, assemble, jumpTo from init.lua;
-- shift, ticks, tribes, groupSize, giveMove, route, enemySite
function M.install(env)
  local G, F = {}, {}
  local name = "attack-move"

  local orderUnit = env.scan(AOB_ORDER_UNIT, "the attack order on a unit")
  local orderBuilding = env.scan(AOB_ORDER_BUILDING, "the attack order on a building")
  local order = env.scan(AOB_ORDER, "the click's order")
  G.order = rd32(order + 1)
  G.clickedUnit = rd32(orderUnit + 6)
  G.clickedBuilding = rd32(orderBuilding + 2)
  G.units = env.readOperand(orderUnit, { 0x1C, { 0x3B, 0x8A } }, "the unit array") - U.UID
  G.unitsThis = env.readOperand(orderUnit, { 0x2F, { 0xB9 } }, "the units")
  G.buildings = rd32(orderBuilding + 0x16) - B.UID
  F.attackUnit = core.exposeCode(env.readCallTarget(orderUnit, 0x34, "the attack order on a unit"), 6, 1)
  F.attackBuilding = core.exposeCode(env.readCallTarget(orderBuilding, 0x23, "the attack order on a building"), 5, 1)
  F.move = core.exposeCode(env.giveMove, 6, 1)
  local cursor = env.enemySite
  G.areas = env.readOperand(cursor, { 0x64, { 0x0F, 0xBF, 0x2C, 0x55 } }, "the area layer")
  G.player = env.readOperand(cursor, { 0xA9, { 0xA1 } }, "the player")
  G.pathThis = env.readOperand(cursor, { 0xB3, { 0xB9 } }, "the path finder")
  F.connected = core.exposeCode(env.readCallTarget(cursor, 0xB8, "the area test"), 5, 1)
  G.teams = rd32(env.scan(AOB_TEAMS, "the team table") + 3)
  G.rows = rd32(env.scan(AOB_TILE_ROWS, "the map rows") + 6)
  G.ranges = env.readOperand(env.scan(AOB_XBOW_RANGE, "the shooting ranges"), { 5, { 0x8B, 0x0D } },
    "the shooting ranges") - 7 * 4
  local stop = env.scan(AOB_STOP, "the Stop button")
  if rd32(stop + 2) ~= env.tribes then error("the Stop button is not the code this module knows", 0) end

  hooks.registerHookCallback("afterInit", function()
    -- Custom Projectiles fires only within the range its projectile file sets
    local projectiles = modules["custom-projectiles"]
    if projectiles and type(projectiles.getUnitRanges) == "function" then G.caps = projectiles:getUnitRanges() end
    local rebalancer = modules.rebalancer
    if not rebalancer then return end
    if type(rebalancer.getBowRanges) == "function" then G.bowRanges = rebalancer:getBowRanges() end
    if type(rebalancer.getSiegeRanges) == "function" then G.siegeRanges = rebalancer:getSiegeRanges() end
  end)

  local active = core.allocate(4, true)
  local groups, broken = {}, false

  local function unit(id) return G.units + id * UNIT_SIZE end
  local function building(id) return G.buildings + id * BUILDING_SIZE end
  local function group(id) return env.tribes + id * env.groupSize end
  local function rangeOf(kind)
    local reach = G.bowRanges and G.bowRanges[kind] or G.siegeRanges and G.siegeRanges[SIEGE_KEYS[kind]]
      or rd32(G.ranges + MOVABLE[kind] * 4)
    local cap = G.caps and tonumber(G.caps[kind])
    return cap and cap > 0 and cap < reach and cap or reach
  end
  local function distance(ax, ay, bx, by) return math.sqrt((ax - bx) ^ 2 + (ay - by) ^ 2) end
  local function tileAt(x, y)
    if x < 1 or y < 1 or x >= MAP_SIZE - 1 or y >= MAP_SIZE - 1 then return nil end
    -- the map is a diamond: a row's tiles start this many columns in from either side
    local edge = rd32(G.rows + ROW_EDGE + y * 12)
    if x < edge or x >= MAP_SIZE - edge then return nil end
    return rd32(G.rows + y * 12) + x
  end
  local function alive(id, uid)
    local u = unit(id)
    return rd32(u + U.UID) == uid and rd16(u + U.STATE) == 2 and rd16(u + U.DYING) == 0
  end

  -- Every group on its way with its men, and the enemies' fighters.
  local function census(owner)
    local men, foes, mine = {}, {}, rd32(G.teams + owner * 4)
    for id = 1, rd32(G.unitsThis) - 1 do
      local u = unit(id)
      if rd16(u + U.STATE) == 2 and rd16(u + U.DYING) == 0 then
        local p = rd16(u + U.OWNER)
        if p == owner then
          local g = rd16(u + U.GROUP)
          if groups[g] then
            men[g] = men[g] or {}
            table.insert(men[g], { id = id, kind = rd16(u + U.TYPE), x = rd16(u + U.X), y = rd16(u + U.Y) })
          end
        elseif p > 0 and p <= 8 and FIGHTERS[rd16(u + U.TYPE)] and rd32(G.teams + p * 4) ~= mine then
          foes[#foes + 1] = { id = id, uid = rd32(u + U.UID), x = rd16(u + U.X), y = rd16(u + U.Y) }
        end
      end
    end
    return men, foes
  end

  -- The middle of a group, the man nearest to it, and the range all of them have.
  -- nil when somebody in it can't both shoot and walk.
  local function describe(men)
    local x, y, range = 0, 0, nil
    for _, man in ipairs(men) do
      if not MOVABLE[man.kind] then return nil end
      local r = rangeOf(man.kind)
      range = range and math.min(range, r) or r
      x, y = x + man.x, y + man.y
    end
    x, y = x / #men, y / #men
    local lead, best
    for _, man in ipairs(men) do
      local d = distance(x, y, man.x, man.y)
      if not best or d < best then lead, best = man, d end
    end
    return { x = x, y = y, range = range, lead = lead }
  end

  -- A spot to shoot from that they can walk to: on the straight way, else round the target.
  local function findSpot(owner, at, tx, ty)
    local from = rd16(G.areas + rd32(unit(at.lead.id) + U.TILE) * 2)
    local angle = math.atan(at.y - ty, at.x - tx)
    for _, part in ipairs(STAND) do
      for step = 0, 24 do
        local turn = (step + 1) // 2 * (step % 2 == 0 and 1 or -1) * math.pi / 12
        local x = math.floor(tx + math.cos(angle + turn) * at.range * part + 0.5)
        local y = math.floor(ty + math.sin(angle + turn) * at.range * part + 0.5)
        local tile = tileAt(x, y)
        local area = tile and rd16(G.areas + tile * 2) or 0
        if area ~= 0 and (area == from or F.connected(G.pathThis, owner, area, from, 1) ~= 0) then return x, y end
      end
    end
  end

  local function shootsAt(men, id, uid)
    for _, man in ipairs(men) do
      local u = unit(man.id)
      if rd32(u + U.AIM) == uid or rd16(u + U.SHOOT) == id then return true end
    end
    return false
  end

  -- One look at a group; false ends its advance.
  local function look(g, S, men, foes, now)
    if not men or rd32(group(g) + GROUP_UID) ~= S.uid then return false end
    local at = describe(men)
    if not at then return false end
    local tx, ty
    if S.building then
      local b = building(S.building)
      local state = rd16(b + B.STATE)
      if rd32(b + B.UID) ~= S.target or state == 0 or state == 3 then return false end
      local half = rd32(b + B.SIZE) // 2
      tx, ty = rd16(b + B.X) + half, rd16(b + B.Y) + half
    else
      if not alive(S.unit, S.target) then return false end
      tx, ty = rd16(unit(S.unit) + U.X), rd16(unit(S.unit) + U.Y)
    end
    local reach = at.range * NEAR

    -- the target itself is near enough
    local d = distance(at.x, at.y, tx, ty)
    if d <= reach or ((S.arrived or S.closeEnough) and d <= at.range) then
      if S.arrived then
        S.engaged = shootsAt(men, S.unit or -1, S.target) or now - S.since < ENGAGE_TICKS
      else
        S.engaged, S.since = true, now
        S.arrived, S.fight, S.x = true, nil, nil
        if S.building then
          F.attackBuilding(G.unitsThis, g, ATTACK_BUILDING, S.building, S.target)
        else
          F.attackUnit(G.unitsThis, g, ATTACK_UNIT, S.unit, S.target, 0)
        end
      end
      return true
    end
    -- it went away again: after it, unless the player had them stop shooting meanwhile
    if S.arrived and not S.engaged then return false end
    S.arrived, S.closeEnough = false, false

    -- busy with an enemy who came into range on the way
    if S.fight then
      local v = S.fight
      if alive(v.id, v.uid)
          and distance(at.x, at.y, rd16(unit(v.id) + U.X), rd16(unit(v.id) + U.Y)) <= at.range then
        if now - v.tick < ENGAGE_TICKS or shootsAt(men, v.id, v.uid) then return true end
        S.skip[v.uid] = true
      end
      S.fight, S.x = nil, nil
    end
    local nearest, best
    for _, foe in ipairs(foes) do
      local away = distance(at.x, at.y, foe.x, foe.y)
      if away <= reach and foe.uid ~= S.target and not S.skip[foe.uid] and (not best or away < best) then
        nearest, best = foe, away
      end
    end
    if nearest then
      S.fight, S.x = { id = nearest.id, uid = nearest.uid, tick = now }, nil
      F.attackUnit(G.unitsThis, g, ATTACK_UNIT, nearest.id, nearest.uid, 0)
      return true
    end

    -- on the way
    if S.x and distance(S.tx, S.ty, tx, ty) <= STRAY then
      if now - S.moved < ORDER_TICKS then return true end
      for _, man in ipairs(men) do
        local action = rd16(unit(man.id) + U.ACTION)
        if action == STATE_MOVING or action == STATE_WALKING then return true end
      end
      -- they stand: stopped by the player, or there and still not near enough
      if distance(at.x, at.y, S.x, S.y) > 6 or S.tries >= 3 then return false end
      S.tries = S.tries + 1
      if d <= at.range then
        S.closeEnough = true
        return true
      end
    end
    local x, y = findSpot(S.owner, at, tx, ty)
    if not x then return false end
    S.x, S.y, S.tx, S.ty, S.moved = x, y, tx, ty, now
    F.move(G.unitsThis, g, x, y, 0, 1)
    return true
  end

  local function guarded(callback)
    local address = core.allocateCode({ 0x90, 0x90, 0x90, 0x90, 0x90, 0xC3 })
    core.detourCode(function(registers)
      if not broken then
        local ok, problem = pcall(callback)
        if not ok then
          broken = true
          core.writeInteger(active, 0)
          log(WARNING, name .. ": advancing on a target stopped after an error: " .. tostring(problem))
        end
      end
      return registers
    end, address, 5)
    return address
  end

  local function onTick()
    local now, left = rd32(env.ticks), 0
    local men, foes = census(rd32(G.player))
    for g, S in pairs(groups) do
      if not look(g, S, men[g], foes, now) then groups[g] = nil else left = left + 1 end
    end
    core.writeInteger(active, left)
  end

  local function onClick()
    local g, kind = rd32(env.tribes), rd32(G.order)
    groups[g] = nil
    if g > 0 and rd32(env.shift) ~= 0 and (kind == 0xA or kind == 1) then
      local owner = rd32(G.player)
      groups[g] = {}
      local men = census(owner)[g]
      groups[g] = nil
      local now = rd32(env.ticks)
      local S = { uid = rd32(group(g) + GROUP_UID), owner = owner, skip = {}, tries = 0, since = now }
      if kind == 0xA then
        S.unit = rd32(G.clickedUnit)
        S.target = S.unit > 0 and rd32(unit(S.unit) + U.UID)
      else
        S.building = rd32(G.clickedBuilding)
        S.target = S.building > 0 and rd32(building(S.building) + B.UID)
      end
      if S.target and men and describe(men) then groups[g] = S end
    end
    core.writeInteger(active, next(groups) and 1 or 0)
  end

  local function onStop()
    groups[rd32(env.tribes)] = nil
    core.writeInteger(active, next(groups) and 1 or 0)
  end

  local kinds = core.allocate(256, true)
  for kind in pairs(MOVABLE) do core.writeByte(kinds + kind, 1) end
  local values = { SHIFT = env.shift, KINDS = kinds, U_TYPE = G.units + U.TYPE, ACTIVE = active, TICKS = env.ticks,
    LAST_LOOK = core.allocate(4, true), EVERY = EVERY }
  -- a started or loaded game has none of the groups of the one before
  local function newGame()
    groups = {}
    core.writeInteger(active, 0)
    core.writeInteger(values.LAST_LOOK, 0)
  end

  local unitCursor = env.scan(AOB_UNIT_RANGE, "the attack cursor's range on units") + 0x0A
  local buildingCursor = env.scan(AOB_BUILDING_RANGE, "the attack cursor's range on buildings")
  local patches = {}
  local function stage(site, size, script, original)
    values.RESUME = site + size
    patches[#patches + 1] = { site, env.assemble(script, values, original), size }
  end
  values.FAR_AWAY = unitCursor + 8 + rd32(unitCursor + 4)
  stage(unitCursor, 8, UNIT_CURSOR)
  values.FAR_AWAY = buildingCursor + 4 + 0x36
  stage(buildingCursor, 9, BUILDING_CURSOR)
  values.PAD = guarded(onClick)
  stage(order, 5, CLICK, env.originalBytes(order, 5))
  values.PAD = guarded(onTick)
  stage(env.route, 7, TICK, env.originalBytes(env.route, 7))
  values.PAD = guarded(onStop)
  stage(stop, 8, STOP, env.originalBytes(stop, 8))
  modules["map-extensions"]:registerSection(name, {
    initialize = newGame,
    deserialize = newGame,
    serialize = function() end,
  })
  for _, patch in ipairs(patches) do env.jumpTo(patch[1], patch[2], patch[3]) end
  log(INFO, name .. ": Shift + click on an enemy sends shooting troops into range")
end

return M
