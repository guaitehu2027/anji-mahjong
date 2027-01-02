// build55/src/server.ts
import { createServer } from "node:http";
import { readFileSync, writeFileSync as writeFileSync2, existsSync } from "node:fs";
import { join as join2, extname, normalize, dirname as dirname2 } from "node:path";
import { fileURLToPath as fileURLToPath2 } from "node:url";
import { createHash as createHash2, createHmac, pbkdf2Sync, randomBytes, randomUUID as randomUUID2, timingSafeEqual } from "node:crypto";

// build55/src/engine.ts
function matchRounds(state) {
  return state.maxRounds === 8 || state.maxRounds === 16 ? state.maxRounds : null;
}
function isFinalRound(state) {
  const max = matchRounds(state);
  return max !== null && state.round >= max;
}
var WIND_NAMES = ["东", "南", "西", "北"];
var WINDS = ["E", "S", "W", "N"];
var DRAGONS = ["Z", "F", "B"];
var SUITS = ["w", "d", "b"];
var BOT_NAMES = ["电脑·阿竹", "电脑·小茶", "电脑·老梅"];
var TILE_NAMES = {
  E: "东风",
  S: "南风",
  W: "西风",
  N: "北风",
  Z: "红中",
  F: "发财",
  B: "白板",
  h1: "春",
  h2: "夏",
  h3: "秋",
  h4: "冬",
  h5: "梅",
  h6: "兰",
  h7: "竹",
  h8: "菊"
};
var NUM_NAMES = ["", "一", "二", "三", "四", "五", "六", "七", "八", "九"];
var SUIT_NAMES = { w: "万", d: "筒", b: "条" };
function tileName(tile) {
  const named = TILE_NAMES[tile];
  if (named)
    return named;
  const suit = tile[0] ?? "";
  const rank = Number(tile[1] ?? 0);
  return `${NUM_NAMES[rank] ?? ""}${SUIT_NAMES[suit] ?? ""}`;
}
function isSuit(tile) {
  return SUITS.includes(tile[0] ?? "");
}
function rankOf(tile) {
  return Number(tile[1] ?? 0);
}
var SORT_ORDER = (tile) => {
  const suitIdx = SUITS.indexOf(tile[0] ?? "");
  if (suitIdx >= 0)
    return suitIdx * 10 + rankOf(tile);
  const windIdx = WINDS.indexOf(tile);
  if (windIdx >= 0)
    return 100 + windIdx;
  const dragonIdx = DRAGONS.indexOf(tile);
  if (dragonIdx >= 0)
    return 110 + dragonIdx;
  return 120 + Number(tile[1] ?? 0);
};
function sortHand(hand, caishen) {
  return [...hand].sort((a, b) => {
    const aCai = caishen != null && a === caishen ? 0 : 1;
    const bCai = caishen != null && b === caishen ? 0 : 1;
    if (aCai !== bCai)
      return aCai - bCai;
    return SORT_ORDER(a) - SORT_ORDER(b);
  });
}
function buildWall() {
  const wall = [];
  for (const suit of SUITS) {
    for (let rank = 1;rank <= 9; rank++) {
      for (let i = 0;i < 4; i++)
        wall.push(`${suit}${rank}`);
    }
  }
  for (const wind of WINDS)
    for (let i = 0;i < 4; i++)
      wall.push(wind);
  for (const dragon of DRAGONS)
    for (let i = 0;i < 4; i++)
      wall.push(dragon);
  for (let i = 1;i <= 8; i++)
    wall.push(`h${i}`);
  for (let i = wall.length - 1;i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    const tmp = wall[i];
    wall[i] = wall[j];
    wall[j] = tmp;
  }
  return wall;
}
function nextInSequence(tile) {
  if (isSuit(tile))
    return `${tile[0]}${rankOf(tile) % 9 + 1}`;
  const windIdx = WINDS.indexOf(tile);
  if (windIdx >= 0)
    return WINDS[(windIdx + 1) % 4];
  return "E";
}
function isFlowerTile(state, tile) {
  if (tile.startsWith("h"))
    return true;
  if (DRAGONS.includes(tile))
    return true;
  return state.flowerType !== null && tile === state.flowerType;
}
function shortName(name) {
  return name.replace(/^电脑·/, "");
}
function log(state, message, event) {
  state.log.push(message);
  if (state.log.length > 40)
    state.log.splice(0, state.log.length - 40);
  if (event) {
    state.events ??= [];
    state.eventSeq ??= 0;
    state.eventSeq += 1;
    state.events.push({
      seq: state.eventSeq,
      kind: event.kind,
      seat: event.seat,
      tile: event.tile ?? null,
      tiles: event.tiles,
      action: event.action,
      text: event.text,
      dice: event.dice,
      doubleSeat: event.doubleSeat ?? null,
      wall: state.wall.length
    });
    if (state.events.length > 260) {
      state.events.splice(0, state.events.length - 260);
    }
  }
}
function playerAt(state, seat) {
  const player = state.players[seat];
  if (!player)
    throw new Error("座位不存在");
  return player;
}
function markSiCaiShen(state, seat) {
  const player = playerAt(state, seat);
  if (state.caishen !== null && player.hand.filter((t) => t === state.caishen).length >= 4) {
    player.siCaiShen = true;
  }
}
function newRoom(code, hostKey, hostName, hostAvatarKey = null, maxRounds = 8) {
  return {
    phase: "lobby",
    code,
    hostKey,
    players: [makePlayer(hostKey, hostName, false, hostAvatarKey)],
    maxRounds: maxRounds === 16 || maxRounds === null ? maxRounds : 8,
    liuJuCount: 0,
    round: 0,
    dealerSeat: 0,
    wall: [],
    indicator: null,
    caishen: null,
    flowerType: null,
    awaiting: null,
    turnSeat: 0,
    lastDiscard: null,
    piao: null,
    result: null,
    log: [
      `${hostName} 创建了房间（${maxRounds === null ? "不限局数" : `共 ${maxRounds === 16 ? 16 : 8} 局`}）`
    ],
    rollCounter: 0,
    events: [],
    eventSeq: 0,
    discardHistory: [],
    opening: [],
    genQuan: null
  };
}
function makePlayer(key, name, isBot, avatarKey = null) {
  return {
    key,
    name,
    isBot,
    avatarKey,
    auto: false,
    seat: null,
    score: 0,
    hand: [],
    melds: [],
    flowers: [],
    discards: [],
    dice: null,
    rollSeq: null,
    huCount: 0,
    bestRoundGain: 0,
    roundStartScore: 0
  };
}
function splitWilds(hand, caishen) {
  const counts = new Map;
  let wilds = 0;
  for (const tile of hand) {
    if (tile === caishen)
      wilds++;
    else
      counts.set(tile, (counts.get(tile) ?? 0) + 1);
  }
  return { counts, wilds };
}
function canFormSets(counts, wilds, sets) {
  if (sets === 0) {
    if (wilds !== 0)
      return false;
    for (const count of counts.values())
      if (count > 0)
        return false;
    return true;
  }
  let first = null;
  for (const [tile, count] of counts) {
    if (count > 0) {
      first = tile;
      break;
    }
  }
  if (first === null)
    return wilds === sets * 3;
  const firstCount = counts.get(first) ?? 0;
  const useReal = Math.min(3, firstCount);
  const needWild = 3 - useReal;
  if (wilds >= needWild) {
    counts.set(first, firstCount - useReal);
    const ok = canFormSets(counts, wilds - needWild, sets - 1);
    counts.set(first, firstCount);
    if (ok)
      return true;
  }
  if (isSuit(first)) {
    const suit = first[0];
    const rank = rankOf(first);
    for (let start = rank - 2;start <= rank; start++) {
      if (start < 1 || start > 7)
        continue;
      const tiles = [`${suit}${start}`, `${suit}${start + 1}`, `${suit}${start + 2}`];
      const taken = [];
      let wildNeeded = 0;
      for (const tile of tiles) {
        if ((counts.get(tile) ?? 0) > 0)
          taken.push(tile);
        else
          wildNeeded++;
      }
      if (wildNeeded > wilds || !taken.includes(first))
        continue;
      for (const tile of taken)
        counts.set(tile, (counts.get(tile) ?? 0) - 1);
      const ok = canFormSets(counts, wilds - wildNeeded, sets - 1);
      for (const tile of taken)
        counts.set(tile, (counts.get(tile) ?? 0) + 1);
      if (ok)
        return true;
    }
  }
  return false;
}
function isSevenPairs(hand, caishen) {
  if (hand.length !== 14)
    return false;
  const { counts, wilds } = splitWilds(hand, caishen);
  let pairs = 0;
  let singles = 0;
  for (const count of counts.values()) {
    pairs += Math.floor(count / 2);
    if (count % 2 === 1)
      singles++;
  }
  if (wilds < singles)
    return false;
  return pairs + singles + (wilds - singles) / 2 === 7;
}
function isQingQiDui(hand, caishen) {
  if (hand.length !== 14)
    return false;
  const { counts, wilds } = splitWilds(hand, caishen);
  if (wilds !== 0 && wilds !== 2)
    return false;
  let pairs = 0;
  for (const count of counts.values()) {
    if (count % 2 === 1)
      return false;
    pairs += count / 2;
  }
  return pairs + wilds / 2 === 7;
}
function isShisanLan(hand, caishen) {
  if (hand.length !== 14 || !hand.includes(caishen))
    return false;
  const rest = [...hand];
  rest.splice(rest.indexOf(caishen), 1);
  for (const wind of WINDS) {
    if (rest.filter((t) => t === wind).length !== 1)
      return false;
  }
  for (const suit of SUITS) {
    const ranks = rest.filter((t) => t[0] === suit).map(rankOf).sort((a, b) => a - b);
    if (ranks.length !== 3)
      return false;
    const [a = 0, b = 0, c = 0] = ranks;
    if (b - a < 3 || c - b < 3)
      return false;
  }
  return true;
}
var canHuCache = new Map;
function canHu(hand, meldCount, caishen) {
  if (hand.length !== 14 - 3 * meldCount)
    return false;
  const cacheKey = `${meldCount}|${caishen}|${[...hand].sort().join(",")}`;
  const cached = canHuCache.get(cacheKey);
  if (cached !== undefined)
    return cached;
  const result = canHuUncached(hand, meldCount, caishen);
  if (canHuCache.size > 20000)
    canHuCache.clear();
  canHuCache.set(cacheKey, result);
  return result;
}
function canHuUncached(hand, meldCount, caishen) {
  if (meldCount === 0 && (isSevenPairs(hand, caishen) || isShisanLan(hand, caishen))) {
    return true;
  }
  const { counts, wilds } = splitWilds(hand, caishen);
  const sets = 4 - meldCount;
  if (wilds >= 2 && canFormSets(new Map(counts), wilds - 2, sets))
    return true;
  for (const [tile, count] of counts) {
    if (count >= 2) {
      const next = new Map(counts);
      next.set(tile, count - 2);
      if (canFormSets(next, wilds, sets))
        return true;
    }
    if (count >= 1 && wilds >= 1) {
      const next = new Map(counts);
      next.set(tile, count - 1);
      if (canFormSets(next, wilds - 1, sets))
        return true;
    }
  }
  return false;
}
var PLAYABLE_TYPES = [
  ...SUITS.flatMap((suit) => [1, 2, 3, 4, 5, 6, 7, 8, 9].map((r) => `${suit}${r}`)),
  ...WINDS
];
function isBaotou(waitingHand, meldCount, caishen, flowerType) {
  if (waitingHand.length !== 13 - 3 * meldCount)
    return false;
  if (waitingHand.filter((t) => t === caishen).length >= 4)
    return true;
  return PLAYABLE_TYPES.filter((t) => t !== flowerType).every((t) => canHu([...waitingHand, t], meldCount, caishen));
}
function isBaotouHand(hand, meldCount, caishen, flowerType, drawnTile) {
  if (drawnTile !== null) {
    const waiting = [...hand];
    const idx = waiting.indexOf(drawnTile);
    if (idx < 0)
      return false;
    waiting.splice(idx, 1);
    return isBaotou(waiting, meldCount, caishen, flowerType);
  }
  for (const tile of new Set(hand)) {
    const waiting = [...hand];
    waiting.splice(waiting.indexOf(tile), 1);
    if (isBaotou(waiting, meldCount, caishen, flowerType))
      return true;
  }
  return false;
}
function isDaDiao(hand, meldCount) {
  return meldCount === 4 && hand.length === 2 && hand[0] === hand[1];
}
function isQingYiSe(hand, melds, caishen) {
  const nonWildTiles = [
    ...hand.filter((t) => t !== caishen),
    ...melds.flatMap((m) => m.tiles)
  ];
  if (nonWildTiles.length === 0)
    return false;
  const suitsPresent = new Set(nonWildTiles.map((t) => t[0]));
  return suitsPresent.size === 1 && SUITS.includes([...suitsPresent][0] ?? "");
}
function canHuNow(hand, melds, caishen, flowerType, drawnTile, fromGang = false, siCaiShen = false) {
  if (hand.length !== 14 - 3 * melds.length)
    return false;
  const wilds = hand.filter((t) => t === caishen).length;
  if (wilds >= 4)
    return true;
  if (!canHu(hand, melds.length, caishen))
    return false;
  if (isQingYiSe(hand, melds, caishen))
    return true;
  if (wilds >= 3) {
    return (fromGang || siCaiShen) && isBaotouHand(hand, melds.length, caishen, flowerType, drawnTile);
  }
  if (fromGang)
    return true;
  if (!hand.includes(caishen))
    return true;
  if (melds.length === 0 && isShisanLan(hand, caishen))
    return true;
  return isBaotouHand(hand, melds.length, caishen, flowerType, drawnTile);
}
function mustDiscardBeforeHu(state, seat) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "discard" || awaiting.seat !== seat) {
    return false;
  }
  if (state.caishen !== null && playerAt(state, seat).hand.filter((t) => t === state.caishen).length >= 4) {
    return false;
  }
  if (awaiting.drawnTile !== null)
    return false;
  return awaiting.afterClaim === true || playerAt(state, seat).melds.length > 0;
}
function chiDiscardForbidden(state, seat) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "discard" || awaiting.seat !== seat) {
    return null;
  }
  const tile = awaiting.chiForbiddenTile ?? null;
  if (tile === null)
    return null;
  const player = playerAt(state, seat);
  if (awaiting.chiWasLastMeld && player.melds.length === 4 && player.hand.length === 2) {
    return null;
  }
  if (!player.hand.some((t) => t !== tile))
    return null;
  return tile;
}
function waitingTiles(hand, melds, caishen, flowerType, siCaiShen = false) {
  if (hand.length !== 13 - 3 * melds.length)
    return [];
  return PLAYABLE_TYPES.filter((t) => t !== flowerType && canHuNow([...hand, t], melds, caishen, flowerType, t, false, siCaiShen));
}
function tenpaiInfo(waitingHand, melds, caishen, flowerType, siCaiShen = false) {
  const waits = waitingTiles(waitingHand, melds, caishen, flowerType, siCaiShen);
  return {
    waits,
    baotou: waits.length > 0 && isBaotou(waitingHand, melds.length, caishen, flowerType)
  };
}
function tenpaiAfterDiscard(hand, melds, caishen, flowerType, siCaiShen = false, forbidden = null) {
  if (hand.length !== 14 - 3 * melds.length) {
    return { waits: [], baotou: false };
  }
  const waitSet = new Set;
  let baotou = false;
  for (const tile of new Set(hand)) {
    if (tile === forbidden)
      continue;
    const rest = [...hand];
    rest.splice(rest.indexOf(tile), 1);
    const info = tenpaiInfo(rest, melds, caishen, flowerType, siCaiShen);
    if (info.waits.length === 0)
      continue;
    info.waits.forEach((wait) => waitSet.add(wait));
    if (info.baotou)
      baotou = true;
  }
  return {
    waits: PLAYABLE_TYPES.filter((t) => waitSet.has(t)),
    baotou
  };
}
function computeScore(state, seat, fromGang, drawnTile) {
  const player = playerAt(state, seat);
  const caishen = state.caishen;
  const hand = player.hand;
  const meldCount = player.melds.length;
  const lines = [];
  const wilds = hand.filter((t) => t === caishen).length;
  const siCaiShen = wilds >= 4 || player.siCaiShen === true;
  const siCaiUnformed = wilds >= 4 && !canHu(hand, meldCount, caishen);
  if (state.piao && state.piao.seat === seat) {
    lines.push({
      label: state.piao.count > 1 ? `飘 ×${state.piao.count}` : "飘",
      points: 10 * state.piao.count
    });
    if (siCaiShen)
      lines.push({ label: "四财神胡", points: 20 });
    if (player.flowers.length > 0) {
      lines.push({
        label: `花 ×${player.flowers.length}`,
        points: player.flowers.length
      });
    }
    const perPayer = lines.reduce((sum, line) => sum + line.points, 0);
    return { breakdown: lines, perPayer, jieHu: false };
  }
  const baotou = isBaotouHand(hand, meldCount, caishen, state.flowerType, drawnTile);
  const typeLines = [];
  if (!siCaiUnformed) {
    if (meldCount === 0 && isQingQiDui(hand, caishen)) {
      typeLines.push({ label: "清七对", points: 20 });
    }
    if (isQingYiSe(hand, player.melds, caishen)) {
      typeLines.push({ label: "清一色", points: 20 });
    }
    if (isDaDiao(hand, meldCount))
      typeLines.push({ label: "大吊", points: 20 });
    if (player.flowers.length === 0 && !hand.includes(caishen)) {
      typeLines.push({ label: "无花无财", points: 20 });
    }
    if (meldCount === 0 && isShisanLan(hand, caishen)) {
      typeLines.push({ label: "十三烂", points: 20 });
    }
  }
  if (typeLines.length > 0) {
    lines.push(...typeLines);
  } else if (wilds >= 4) {} else if (meldCount === 0 && isSevenPairs(hand, caishen)) {
    lines.push({ label: baotou ? "爆头（七对）" : "七对", points: 2 });
  } else {
    lines.push({ label: baotou ? "爆头" : "平胡", points: 2 });
  }
  if (siCaiShen)
    lines.push({ label: "四财神胡", points: 20 });
  if (player.flowers.length > 0) {
    lines.push({ label: `花 ×${player.flowers.length}`, points: player.flowers.length });
  }
  if (fromGang && !siCaiUnformed) {
    lines.push(wilds === 0 ? { label: "清杠开", points: 5 } : baotou ? { label: "杠爆", points: 5 } : { label: "杠开", points: 3 });
  }
  const jieHu = state.piao !== null && state.piao.seat !== seat;
  const perPayer = lines.reduce((sum, line) => sum + line.points, 0);
  return { breakdown: lines, perPayer, jieHu };
}
function startRound(state) {
  state.phase = "playing";
  state.result = null;
  for (const player of state.players) {
    player.roundStartScore = player.score;
  }
  state.piao = null;
  state.genQuan = {
    alive: true,
    tile: null,
    nextSeat: state.dealerSeat,
    circles: 0
  };
  state.lastDiscard = null;
  state.discardHistory = [];
  state.wall = buildWall();
  const indicator = state.wall.pop();
  state.indicator = indicator;
  state.caishen = nextInSequence(indicator);
  state.flowerType = isSuit(indicator) || WINDS.includes(indicator) ? indicator : "N";
  for (const player of state.players) {
    player.hand = [];
    player.melds = [];
    player.flowers = [];
    player.discards = [];
    player.openingDone = false;
    player.siCaiShen = false;
    player.ready = false;
  }
  for (let seat = 0;seat < 4; seat++) {
    const count = seat === state.dealerSeat ? 14 : 13;
    for (let i = 0;i < count; i++) {
      playerAt(state, seat).hand.push(state.wall.shift());
    }
    playerAt(state, seat).hand = sortHand(playerAt(state, seat).hand, state.caishen);
  }
  state.opening = [];
  for (let offset = 0;offset < 4; offset++) {
    const seat = (state.dealerSeat + offset) % 4;
    state.opening.push({
      seat,
      initialHand: [...playerAt(state, seat).hand],
      batches: [],
      done: false
    });
  }
  state.turnSeat = state.dealerSeat;
  log(state, `第 ${state.round} 局开始，翻出${tileName(indicator)}，${tileName(state.caishen)}是财神，${playerAt(state, state.dealerSeat).name}坐庄`, {
    kind: "round",
    seat: null,
    tile: state.caishen,
    text: `第${state.round}局，财神是${tileName(state.caishen)}`
  });
  const opening = processOpening(state, state.dealerSeat);
  if (!opening.ok)
    return;
  state.awaiting = {
    kind: "discard",
    seat: state.dealerSeat,
    drawnTile: null,
    fromGang: opening.replaced,
    openingDrawnTile: opening.lastReplacement
  };
}
function processOpening(state, seat) {
  const player = playerAt(state, seat);
  if (player.openingDone !== false) {
    return { ok: true, replaced: false, lastReplacement: null };
  }
  const record = (state.opening ?? []).find((r) => r.seat === seat);
  let replaced = false;
  let lastReplacement = null;
  const allFlowers = [];
  for (;; ) {
    const flowers = player.hand.filter((t) => isFlowerTile(state, t));
    if (flowers.length === 0)
      break;
    replaced = true;
    allFlowers.push(...flowers);
    player.hand = player.hand.filter((t) => !isFlowerTile(state, t));
    const replacements = [];
    for (const flower of flowers) {
      player.flowers.push(flower);
      if (state.wall.length === 0) {
        record?.batches.push({ flowers, replacements });
        logBuhua(state, seat, allFlowers);
        endLiuJu(state);
        return { ok: false, replaced, lastReplacement };
      }
      const replacement = state.wall.pop();
      replacements.push(replacement);
      lastReplacement = replacement;
      player.hand.push(replacement);
    }
    record?.batches.push({ flowers, replacements });
  }
  if (allFlowers.length > 0)
    logBuhua(state, seat, allFlowers);
  player.hand = sortHand(player.hand, state.caishen);
  markSiCaiShen(state, seat);
  player.openingDone = true;
  if (record)
    record.done = true;
  return { ok: true, replaced, lastReplacement };
}
function logBuhua(state, seat, flowers) {
  const player = playerAt(state, seat);
  log(state, `${player.name}补花：${flowers.map(tileName).join("、")}`, {
    kind: "flower",
    seat,
    tile: flowers[0] ?? null,
    tiles: [...flowers],
    action: "buhua",
    text: `${shortName(player.name)}补花`
  });
}
function resetReadyForSettlement(state) {
  for (const player of state.players) {
    player.ready = player.isBot || player.auto;
  }
}
function recordRoundEnd(state, winnerSeat, perPayer) {
  if (winnerSeat === null) {
    state.liuJuCount = (state.liuJuCount ?? 0) + 1;
  } else {
    const winner = playerAt(state, winnerSeat);
    winner.huCount = (winner.huCount ?? 0) + 1;
  }
  for (let seat = 0;seat < 4; seat++) {
    const player = playerAt(state, seat);
    const gain = player.roundStartScore !== undefined ? player.score - player.roundStartScore : winnerSeat === null ? 0 : seat === winnerSeat ? perPayer * 3 : -perPayer;
    if (gain > (player.bestRoundGain ?? 0)) {
      player.bestRoundGain = gain;
    }
  }
}
function endLiuJu(state) {
  state.phase = "roundEnd";
  recordRoundEnd(state, null, 0);
  resetReadyForSettlement(state);
  state.awaiting = null;
  state.result = {
    liuJu: true,
    winnerSeat: null,
    jieHu: false,
    breakdown: [],
    perPayer: 0,
    winningHand: [],
    winningTile: null
  };
  log(state, "牌摸完了，流局，庄家不变", {
    kind: "liuju",
    seat: null,
    text: "流局，庄家不变"
  });
}
function doHu(state, seat, fromGang, drawnTile) {
  const player = playerAt(state, seat);
  const { breakdown, perPayer, jieHu } = computeScore(state, seat, fromGang, drawnTile);
  for (let s = 0;s < 4; s++) {
    if (s === seat)
      playerAt(state, s).score += perPayer * 3;
    else
      playerAt(state, s).score -= perPayer;
  }
  recordRoundEnd(state, seat, perPayer);
  const winningTile = drawnTile ?? (state.awaiting?.kind === "discard" ? state.awaiting.openingDrawnTile ?? null : null);
  state.phase = "roundEnd";
  resetReadyForSettlement(state);
  state.awaiting = null;
  state.result = {
    liuJu: false,
    winnerSeat: seat,
    jieHu,
    breakdown,
    perPayer,
    winningHand: sortHand(player.hand, state.caishen),
    winningTile
  };
  const detail = breakdown.map((l) => `${l.label} ${l.points}`).join(" + ");
  log(state, `${player.name}${jieHu ? "截胡" : "自摸胡牌"}！${winningTile ? `胡张${tileName(winningTile)}，` : ""}${detail}，每家给 ${perPayer} 分`, {
    kind: "hu",
    seat,
    action: jieHu ? "jiehu" : "zimohu",
    text: `${shortName(player.name)}${jieHu ? "截胡" : "自摸胡牌"}，每家给${perPayer}分`
  });
}
function logFlower(state, seat, tile, action = "flower") {
  const player = playerAt(state, seat);
  log(state, action === "flowerDraw" ? `${player.name}摸到${tileName(tile)}` : action === "flowerGang" ? `${player.name}杠${tileName(tile)}，补摸一张` : `${player.name}摸到${tileName(tile)}，喊杠补摸`, {
    kind: "flower",
    seat,
    tile,
    action,
    text: action === "flowerDraw" ? `${shortName(player.name)}摸到${tileName(tile)}` : action === "flowerGang" ? `${shortName(player.name)}杠，补摸一张` : `${shortName(player.name)}摸到${tileName(tile)}，杠`
  });
}
function drawFor(state, seat, fromGang, chiForbiddenTile = null, chiWasLastMeld = false) {
  if (!processOpening(state, seat).ok)
    return;
  drawTileFor(state, seat, fromGang, fromGang, chiForbiddenTile, chiWasLastMeld);
}
function drawTileFor(state, seat, replacementStart, gangDrawStart, chiForbiddenTile = null, chiWasLastMeld = false) {
  const player = playerAt(state, seat);
  let replacement = replacementStart;
  let gangDraw = gangDrawStart;
  for (;; ) {
    if (state.wall.length === 0) {
      endLiuJu(state);
      return;
    }
    const tile = replacement ? state.wall.pop() : state.wall.shift();
    if (isFlowerTile(state, tile)) {
      if (!isBotControlled(player)) {
        state.turnSeat = seat;
        state.awaiting = {
          kind: "flowerGang",
          seat,
          tile,
          chiForbiddenTile,
          chiWasLastMeld
        };
        logFlower(state, seat, tile, "flowerDraw");
        return;
      }
      player.flowers.push(tile);
      logFlower(state, seat, tile);
      replacement = true;
      gangDraw = true;
      continue;
    }
    player.hand = sortHand([...player.hand, tile], state.caishen);
    markSiCaiShen(state, seat);
    state.turnSeat = seat;
    state.awaiting = {
      kind: "discard",
      seat,
      drawnTile: tile,
      fromGang: gangDraw,
      chiForbiddenTile,
      chiWasLastMeld
    };
    return;
  }
}
function doFlowerGang(state, seat) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "flowerGang" || awaiting.seat !== seat) {
    throw new Error("现在没有花要杠");
  }
  const player = playerAt(state, seat);
  player.flowers.push(awaiting.tile);
  logFlower(state, seat, awaiting.tile, "flowerGang");
  drawTileFor(state, seat, true, true, awaiting.chiForbiddenTile ?? null, awaiting.chiWasLastMeld ?? false);
}
function openingPending(state, seat) {
  return playerAt(state, seat).openingDone === false;
}
function claimOptionsFor(state, discardSeat, tile) {
  if (tile === state.caishen)
    return [];
  if (tile === state.flowerType)
    return [];
  const options = [];
  const eligible = state.piao ? [state.piao.seat] : [0, 1, 2, 3].filter((s) => s !== discardSeat);
  for (const seat of eligible) {
    if (seat === discardSeat)
      continue;
    const player = playerAt(state, seat);
    const copies = player.hand.filter((t) => t === tile).length;
    const canPeng = copies >= 2;
    const canGang = !state.piao && copies >= 3;
    const chiCombos = [];
    const isShangjiaDiscard = seat === (discardSeat + 1) % 4;
    if (isShangjiaDiscard && isSuit(tile)) {
      const suit = tile[0];
      const rank = rankOf(tile);
      for (const start of [rank - 2, rank - 1, rank]) {
        if (start < 1 || start > 7)
          continue;
        const needed = [start, start + 1, start + 2].filter((r) => r !== rank).map((r) => `${suit}${r}`);
        const [a, b] = needed;
        if (a === state.caishen || b === state.caishen)
          continue;
        if (a === state.flowerType || b === state.flowerType)
          continue;
        if (!player.hand.includes(a) || !player.hand.includes(b))
          continue;
        const rest = [...player.hand];
        rest.splice(rest.indexOf(a), 1);
        rest.splice(rest.indexOf(b), 1);
        const hasOtherDiscard = rest.some((t) => t !== tile && !isFlowerTile(state, t));
        if (!hasOtherDiscard && player.melds.length !== 3)
          continue;
        chiCombos.push([a, b]);
      }
    }
    if (canPeng || canGang || chiCombos.length > 0) {
      options.push({ seat, canPeng, canGang, chiCombos });
    }
  }
  return options;
}
function ensureGenQuan(state) {
  if (state.genQuan !== undefined)
    return;
  state.genQuan = state.phase === "playing" && (state.discardHistory ?? []).length === 0 ? { alive: true, tile: null, nextSeat: state.dealerSeat, circles: 0 } : null;
}
function settleGenQuan(state, chainTile, doubleSeat) {
  const dealerSeat = state.dealerSeat;
  const dealer = playerAt(state, dealerSeat);
  const dice = [
    1 + Math.floor(Math.random() * 6),
    1 + Math.floor(Math.random() * 6)
  ];
  const sum = dice[0] + dice[1];
  let total = 0;
  for (let seat = 0;seat < 4; seat++) {
    if (seat === dealerSeat)
      continue;
    const pay = seat === doubleSeat ? sum * 2 : sum;
    playerAt(state, seat).score += pay;
    total += pay;
  }
  dealer.score -= total;
  const diceText = `${dice[0]}+${dice[1]}=${sum}点`;
  const payText = doubleSeat !== null ? `给${shortName(playerAt(state, doubleSeat).name)} ${sum * 2} 分（财神顶替翻倍），给下家、对家各 ${sum} 分，庄家扣 ${total} 分` : `给其他三家各 ${sum} 分，庄家扣 ${total} 分`;
  log(state, `跟圈成功！四家都打了${tileName(chainTile)}${doubleSeat !== null ? "（上家用财神顶替）" : ""}，庄家${dealer.name}摇出 ${diceText}，${payText}`, {
    kind: "genquan",
    seat: dealerSeat,
    tile: chainTile,
    action: "genquan",
    dice,
    doubleSeat,
    text: `跟圈成功！庄家摇出${diceText}，${payText}`
  });
}
function trackGenQuan(state, seat, tile) {
  const genQuan = state.genQuan;
  if (!genQuan || !genQuan.alive)
    return;
  const breakChain = () => {
    genQuan.alive = false;
    genQuan.tile = null;
  };
  if (seat !== genQuan.nextSeat) {
    breakChain();
    return;
  }
  if (genQuan.tile === null) {
    genQuan.tile = tile;
    genQuan.nextSeat = (seat + 1) % 4;
    return;
  }
  const shangjiaSeat = (state.dealerSeat + 3) % 4;
  const substitute = seat === shangjiaSeat && tile === state.caishen && genQuan.tile !== state.caishen;
  if (tile !== genQuan.tile && !substitute) {
    breakChain();
    return;
  }
  if (seat !== shangjiaSeat) {
    genQuan.nextSeat = (seat + 1) % 4;
    return;
  }
  const chainTile = genQuan.tile;
  genQuan.tile = null;
  genQuan.nextSeat = state.dealerSeat;
  genQuan.circles += 1;
  settleGenQuan(state, chainTile, substitute ? seat : null);
}
function genQuanFollowTile(state, seat) {
  const genQuan = state.genQuan;
  if (!genQuan || !genQuan.alive || genQuan.tile === null)
    return null;
  if (genQuan.nextSeat !== seat)
    return null;
  const player = playerAt(state, seat);
  const caishen = state.caishen;
  const shangjiaSeat = (state.dealerSeat + 3) % 4;
  if (seat === shangjiaSeat && genQuan.tile !== caishen && player.hand.includes(caishen)) {
    if (!player.hand.includes(genQuan.tile))
      return caishen;
    const rest = [...player.hand];
    rest.splice(rest.indexOf(caishen), 1);
    if (isBaotou(rest, player.melds.length, caishen, state.flowerType)) {
      return caishen;
    }
  }
  return player.hand.includes(genQuan.tile) ? genQuan.tile : null;
}
function doDiscard(state, seat, tile) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "discard" || awaiting.seat !== seat) {
    throw new Error("还没轮到你出牌");
  }
  const player = playerAt(state, seat);
  markSiCaiShen(state, seat);
  const idx = player.hand.indexOf(tile);
  if (idx < 0)
    throw new Error("手里没有这张牌");
  const moDa = state.piao !== null && state.piao.seat !== seat;
  if (moDa && tile !== awaiting.drawnTile) {
    throw new Error("飘中只能摸打：打出刚摸到的牌");
  }
  if (chiDiscardForbidden(state, seat) === tile) {
    throw new Error(`刚吃进${tileName(tile)}，不能马上打同名的${tileName(tile)}，换一张打（做大吊听牌除外）`);
  }
  ensureGenQuan(state);
  player.hand.splice(idx, 1);
  player.discards.push(tile);
  state.lastDiscard = { seat, tile };
  state.discardHistory ??= [];
  state.discardHistory.push({ seat, tile, claimedBy: null });
  const voluntaryCaishen = tile === state.caishen && !moDa;
  if (voluntaryCaishen) {
    const count = state.piao && state.piao.seat === seat ? state.piao.count + 1 : 1;
    state.piao = { seat, count };
    log(state, `${player.name}打出财神${count > 1 ? `，飘 ×${count}` : "，飘"}！其他人只能摸打`, {
      kind: "piao",
      seat,
      tile,
      action: "piao",
      text: `${shortName(player.name)}打出财神，飘${count > 1 ? `，第${count}飘` : ""}`
    });
    trackGenQuan(state, seat, tile);
    drawFor(state, (seat + 1) % 4, false);
    return;
  }
  if (state.piao && state.piao.seat === seat && tile !== state.caishen) {
    state.piao = null;
    log(state, `${player.name}摸牌没胡，飘失效，恢复正常打`, {
      kind: "piao",
      seat,
      action: "piaoshixiao",
      text: `${shortName(player.name)}飘失效`
    });
  }
  log(state, `${player.name}打出${tileName(tile)}`, {
    kind: "discard",
    seat,
    tile,
    action: "dachu",
    text: `${shortName(player.name)}打出${tileName(tile)}`
  });
  trackGenQuan(state, seat, tile);
  const options = state.piao && state.piao.seat === seat ? [] : claimOptionsFor(state, seat, tile);
  const nextSeat = (seat + 1) % 4;
  const pengOption = options.find((o) => o.canPeng || o.canGang);
  if (pengOption && pengOption.seat !== nextSeat) {
    const staged = openingPending(state, nextSeat);
    state.awaiting = {
      kind: "claim",
      discardSeat: seat,
      tile,
      options,
      responses: {},
      ...staged ? { stage: "peng" } : {}
    };
    return;
  }
  if (openingPending(state, nextSeat)) {
    if (!processOpening(state, nextSeat).ok)
      return;
    const refreshed = (state.piao && state.piao.seat === seat ? [] : claimOptionsFor(state, seat, tile)).filter((o) => o.seat === nextSeat);
    if (refreshed.length === 0) {
      drawFor(state, nextSeat, false);
      return;
    }
    state.awaiting = {
      kind: "claim",
      discardSeat: seat,
      tile,
      options: refreshed,
      responses: {},
      stage: "buhua"
    };
    return;
  }
  if (options.length === 0) {
    drawFor(state, nextSeat, false);
    return;
  }
  state.awaiting = {
    kind: "claim",
    discardSeat: seat,
    tile,
    options,
    responses: {}
  };
}
function applyClaim(state, discardSeat, tile, seat, response) {
  const discarder = playerAt(state, discardSeat);
  const claimant = playerAt(state, seat);
  if (state.genQuan?.alive) {
    state.genQuan.alive = false;
    state.genQuan.tile = null;
  }
  markSiCaiShen(state, seat);
  const discardIdx = discarder.discards.lastIndexOf(tile);
  if (discardIdx >= 0)
    discarder.discards.splice(discardIdx, 1);
  state.lastDiscard = null;
  const history = state.discardHistory ?? [];
  for (let i = history.length - 1;i >= 0; i--) {
    const record = history[i];
    if (record && record.seat === discardSeat && record.tile === tile && record.claimedBy === null) {
      record.claimedBy = seat;
      break;
    }
  }
  const takeFromHand = (t) => {
    const i = claimant.hand.indexOf(t);
    if (i >= 0)
      claimant.hand.splice(i, 1);
  };
  if (response.claim === "chi" && response.chiTiles) {
    const [a, b] = response.chiTiles;
    takeFromHand(a);
    takeFromHand(b);
    claimant.melds.push({
      type: "chi",
      tiles: sortHand([a, b, tile]),
      fromSeat: discardSeat
    });
    log(state, `${claimant.name}吃${tileName(tile)}`, {
      kind: "claim",
      seat,
      tile,
      action: "chi",
      text: `${shortName(claimant.name)}吃${tileName(tile)}`
    });
    if (!processOpening(state, seat).ok)
      return;
    state.turnSeat = seat;
    state.awaiting = {
      kind: "discard",
      seat,
      drawnTile: null,
      fromGang: false,
      afterClaim: true,
      chiForbiddenTile: tile,
      chiWasLastMeld: claimant.melds.length === 4
    };
  } else if (response.claim === "peng") {
    takeFromHand(tile);
    takeFromHand(tile);
    claimant.melds.push({
      type: "peng",
      tiles: [tile, tile, tile],
      fromSeat: discardSeat
    });
    log(state, `${claimant.name}碰${tileName(tile)}`, {
      kind: "claim",
      seat,
      tile,
      action: "peng",
      text: `${shortName(claimant.name)}碰${tileName(tile)}`
    });
    if (!processOpening(state, seat).ok)
      return;
    state.turnSeat = seat;
    state.awaiting = {
      kind: "discard",
      seat,
      drawnTile: null,
      fromGang: false,
      afterClaim: true
    };
  } else if (response.claim === "gang") {
    takeFromHand(tile);
    takeFromHand(tile);
    takeFromHand(tile);
    claimant.melds.push({
      type: "gang",
      tiles: [tile, tile, tile, tile],
      fromSeat: discardSeat
    });
    log(state, `${claimant.name}杠${tileName(tile)}`, {
      kind: "claim",
      seat,
      tile,
      action: "gang",
      text: `${shortName(claimant.name)}杠${tileName(tile)}`
    });
    drawFor(state, seat, true);
  }
}
function resolveClaims(state) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "claim")
    return false;
  const { discardSeat, tile, options, responses } = awaiting;
  if (awaiting.stage === "peng") {
    const pengOption = options.find((o) => o.canPeng || o.canGang);
    if (!pengOption)
      return false;
    const response = responses[String(pengOption.seat)];
    if (!response)
      return false;
    if (response.claim === "peng" || response.claim === "gang") {
      applyClaim(state, discardSeat, tile, pengOption.seat, response);
      return true;
    }
    const nextSeat = (discardSeat + 1) % 4;
    if (pengOption.seat === nextSeat) {
      drawFor(state, nextSeat, false);
      return true;
    }
    if (!processOpening(state, nextSeat).ok)
      return true;
    const refreshed = claimOptionsFor(state, discardSeat, tile).find((o) => o.seat === nextSeat);
    if (!refreshed) {
      drawFor(state, nextSeat, false);
      return true;
    }
    awaiting.options = [refreshed];
    awaiting.responses = {};
    awaiting.stage = "buhua";
    return true;
  }
  if (!options.every((o) => responses[String(o.seat)]))
    return false;
  const chosen = (claim) => options.find((o) => responses[String(o.seat)]?.claim === claim);
  const winner = chosen("gang") ?? chosen("peng") ?? chosen("chi");
  if (winner) {
    applyClaim(state, discardSeat, tile, winner.seat, responses[String(winner.seat)]);
  } else {
    drawFor(state, (discardSeat + 1) % 4, false);
  }
  return true;
}
function respondClaim(state, seat, response) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "claim")
    throw new Error("现在没有可吃碰杠的牌");
  const option = awaiting.options.find((o) => o.seat === seat);
  if (!option)
    throw new Error("这张牌你不能吃碰杠");
  if (awaiting.stage === "peng") {
    const pengOption = awaiting.options.find((o) => o.canPeng || o.canGang);
    if (!pengOption || pengOption.seat !== seat) {
      throw new Error("现在还不能拿这张牌");
    }
    if (response.claim === "chi") {
      const combo = option.chiCombos.find(([a, b]) => response.chiTiles && (a === response.chiTiles[0] && b === response.chiTiles[1] || a === response.chiTiles[1] && b === response.chiTiles[0]));
      if (!combo)
        throw new Error("不能这样吃");
      if (!processOpening(state, seat).ok)
        return;
      const refreshed = claimOptionsFor(state, awaiting.discardSeat, awaiting.tile).find((o) => o.seat === seat);
      if (!refreshed) {
        drawFor(state, (awaiting.discardSeat + 1) % 4, false);
        return;
      }
      awaiting.options = [refreshed];
      awaiting.responses = {};
      awaiting.stage = "buhua";
      return;
    }
  }
  if (response.claim === "peng" && !option.canPeng)
    throw new Error("不能碰这张牌");
  if (response.claim === "gang" && !option.canGang)
    throw new Error("不能杠这张牌");
  if (response.claim === "chi") {
    const combo = option.chiCombos.find(([a, b]) => response.chiTiles && (a === response.chiTiles[0] && b === response.chiTiles[1] || a === response.chiTiles[1] && b === response.chiTiles[0]));
    if (!combo)
      throw new Error("不能这样吃");
    response = { claim: "chi", chiTiles: combo };
  }
  awaiting.responses[String(seat)] = response;
}
function selfGangOptions(state, seat) {
  const player = playerAt(state, seat);
  const options = [];
  const counts = new Map;
  for (const tile of player.hand)
    counts.set(tile, (counts.get(tile) ?? 0) + 1);
  for (const [tile, count] of counts) {
    if (count === 4 && tile !== state.caishen) {
      options.push({ tile, kind: "angang" });
    }
  }
  for (const meld of player.melds) {
    if (meld.type === "peng") {
      const tile = meld.tiles[0];
      if (player.hand.includes(tile))
        options.push({ tile, kind: "bugang" });
    }
  }
  return options;
}
function doSelfGang(state, seat, tile) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "discard" || awaiting.seat !== seat) {
    throw new Error("还没轮到你");
  }
  if (state.piao && state.piao.seat !== seat) {
    throw new Error("飘中只能摸打，不能杠");
  }
  const player = playerAt(state, seat);
  const option = selfGangOptions(state, seat).find((o) => o.tile === tile);
  if (!option)
    throw new Error("这张牌不能杠");
  if (option.kind === "angang") {
    player.hand = player.hand.filter((t) => t !== tile);
    player.melds.push({ type: "angang", tiles: [tile, tile, tile, tile], fromSeat: null });
    log(state, `${player.name}暗杠`, {
      kind: "gang",
      seat,
      action: "angang",
      text: `${shortName(player.name)}暗杠`
    });
  } else {
    const idx = player.hand.indexOf(tile);
    player.hand.splice(idx, 1);
    const meld = player.melds.find((m) => m.type === "peng" && m.tiles[0] === tile);
    if (meld) {
      meld.type = "gang";
      meld.tiles.push(tile);
    }
    log(state, `${player.name}补杠${tileName(tile)}`, {
      kind: "gang",
      seat,
      tile,
      action: "bugang",
      text: `${shortName(player.name)}补杠${tileName(tile)}`
    });
  }
  drawFor(state, seat, true, awaiting.chiForbiddenTile ?? null, awaiting.chiWasLastMeld ?? false);
}
function doSelfHu(state, seat) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "discard" || awaiting.seat !== seat) {
    throw new Error("还没轮到你");
  }
  const player = playerAt(state, seat);
  const caishen = state.caishen;
  if (mustDiscardBeforeHu(state, seat)) {
    throw new Error("吃碰后不能直接胡，先打一张出去，等自摸才能胡");
  }
  if (player.hand.filter((t) => t === caishen).length < 4 && !canHu(player.hand, player.melds.length, caishen)) {
    throw new Error("这手牌还不能胡");
  }
  if (!canHuNow(player.hand, player.melds, caishen, state.flowerType, awaiting.drawnTile, awaiting.fromGang, player.siCaiShen === true)) {
    if (player.hand.filter((t) => t === caishen).length >= 3) {
      throw new Error("手里有三个财神，必须先飘掉一张，或者杠爆才能胡（清一色可以直接胡）");
    }
    throw new Error("手里有财神，必须爆头才能胡（十三烂、清一色、杠开、补花杠开除外）");
  }
  doHu(state, seat, awaiting.fromGang, awaiting.drawnTile);
}
function addBot(state) {
  if (state.phase !== "lobby")
    throw new Error("游戏已经开始了，不能再加电脑");
  if (state.players.length >= 4)
    throw new Error("四个座位都满了");
  const usedNames = new Set(state.players.map((player) => player.name));
  const name = BOT_NAMES.find((botName) => !usedNames.has(botName));
  if (!name)
    throw new Error("电脑座位已经加满了");
  state.players.push(makePlayer(null, name, true));
  log(state, `房主加了${name}补位`);
  return name;
}
function removeBot(state, name) {
  if (state.phase !== "lobby")
    throw new Error("游戏已经开始了，不能移走电脑");
  const index = state.players.findIndex((player) => player.isBot && player.name === name);
  if (index < 0)
    throw new Error("这个电脑座位已经不在了");
  state.players.splice(index, 1);
  log(state, `${name}离开了座位，等朋友加入`);
}
function startGame(state) {
  if (state.phase !== "lobby")
    throw new Error("游戏已经开始了");
  if (state.players.length < 4) {
    throw new Error(`还差 ${4 - state.players.length} 个人，先等朋友加入，或者点“加电脑”补位`);
  }
  state.phase = "dice";
  log(state, "四个人齐了，摇骰子定座位");
}
function rollDice(state, player) {
  if (state.phase !== "dice")
    throw new Error("现在不是摇骰子的时候");
  if (player.dice)
    throw new Error("你已经摇过了");
  player.dice = [
    1 + Math.floor(Math.random() * 6),
    1 + Math.floor(Math.random() * 6)
  ];
  player.rollSeq = ++state.rollCounter;
  log(state, `${player.name}摇出 ${player.dice[0]} + ${player.dice[1]} = ${player.dice[0] + player.dice[1]} 点`);
}
function assignSeatsAndStart(state) {
  const sorted = [...state.players].sort((a, b) => {
    const sumA = (a.dice?.[0] ?? 0) + (a.dice?.[1] ?? 0);
    const sumB = (b.dice?.[0] ?? 0) + (b.dice?.[1] ?? 0);
    if (sumB !== sumA)
      return sumB - sumA;
    return (a.rollSeq ?? 0) - (b.rollSeq ?? 0);
  });
  sorted.forEach((player, seat) => {
    player.seat = seat;
  });
  state.players = sorted;
  state.dealerSeat = 0;
  state.round = 1;
  log(state, `座位定好：${sorted.map((p, i) => `${WIND_NAMES[i]}位 ${p.name}`).join("，")}，东位坐庄`);
  startRound(state);
}
function restartGame(state) {
  if (state.phase === "lobby")
    throw new Error("还没开局，不用重新开");
  for (const player of state.players) {
    player.score = 0;
    player.seat = null;
    player.dice = null;
    player.rollSeq = null;
    player.hand = [];
    player.melds = [];
    player.flowers = [];
    player.discards = [];
    player.ready = false;
    player.huCount = 0;
    player.bestRoundGain = 0;
    player.roundStartScore = 0;
  }
  state.liuJuCount = 0;
  state.round = 0;
  state.dealerSeat = 0;
  state.result = null;
  state.awaiting = null;
  state.piao = null;
  state.lastDiscard = null;
  state.discardHistory = [];
  state.opening = [];
  state.genQuan = null;
  state.wall = [];
  state.indicator = null;
  state.caishen = null;
  state.flowerType = null;
  state.turnSeat = 0;
  state.phase = "dice";
  log(state, "重新开局，分数清零，摇骰子定座位");
}
function nextRound(state) {
  if (state.phase !== "roundEnd")
    throw new Error("这一局还没结束");
  if (isFinalRound(state)) {
    throw new Error("这一场已经打满了，看本场总结，再来一场重新开");
  }
  const dealerSeat = state.result && !state.result.liuJu && state.result.winnerSeat !== null ? state.result.winnerSeat : state.dealerSeat;
  if (dealerSeat !== 0) {
    state.players = [0, 1, 2, 3].map((offset) => playerAt(state, (dealerSeat + offset) % 4));
    state.players.forEach((player, seat) => {
      player.seat = seat;
    });
  }
  state.dealerSeat = 0;
  state.round += 1;
  startRound(state);
}
function isReady(player) {
  return player.isBot || player.auto || player.ready === true;
}
function maybeStartNextRound(state) {
  if (state.phase !== "roundEnd")
    return false;
  if (!state.players.every(isReady))
    return false;
  if (isFinalRound(state)) {
    restartGame(state);
  } else {
    nextRound(state);
  }
  return true;
}
function readyForNextRound(state, seat) {
  if (state.phase !== "roundEnd")
    throw new Error("这一局还没结束");
  const player = playerAt(state, seat);
  if (!isReady(player)) {
    player.ready = true;
    log(state, isFinalRound(state) ? `${player.name}已准备再来一场` : `${player.name}已准备`);
  }
  maybeStartNextRound(state);
}
function tileUsefulness(hand, tile, caishen) {
  if (tile === caishen)
    return 999;
  const copies = hand.filter((t) => t === tile).length;
  let score = (copies - 1) * 4;
  if (isSuit(tile)) {
    const suit = tile[0];
    const rank = rankOf(tile);
    for (const delta of [-2, -1, 1, 2]) {
      const neighbor = `${suit}${rank + delta}`;
      if (neighbor !== caishen && hand.includes(neighbor)) {
        score += 3 - Math.abs(delta);
      }
    }
    if (rank === 1 || rank === 9)
      score -= 0.5;
  }
  return score;
}
function botChooseDiscard(state, seat) {
  const player = playerAt(state, seat);
  const caishen = state.caishen;
  const hand = player.hand;
  const meldCount = player.melds.length;
  if (hand.filter((t) => t === caishen).length >= 3 && canHu(hand, meldCount, caishen)) {
    return caishen;
  }
  if (hand.includes(caishen) && !(state.piao && state.piao.seat !== seat)) {
    const rest = [...hand];
    rest.splice(rest.indexOf(caishen), 1);
    if (isBaotou(rest, meldCount, caishen, state.flowerType))
      return caishen;
  }
  const forbidden = chiDiscardForbidden(state, seat);
  const candidates = [
    ...new Set(hand.filter((t) => t !== caishen && t !== forbidden))
  ];
  if (candidates.length === 0) {
    return hand.find((t) => t !== forbidden) ?? hand[0];
  }
  const byUsefulness = [...candidates].sort((a, b) => tileUsefulness(hand, a, caishen) - tileUsefulness(hand, b, caishen));
  let bestTenpai = null;
  for (const tile of byUsefulness.slice(0, 7)) {
    const rest = [...hand];
    rest.splice(rest.indexOf(tile), 1);
    let waits = 0;
    for (const t of PLAYABLE_TYPES) {
      if (t === state.flowerType)
        continue;
      if (canHuNow([...rest, t], player.melds, caishen, state.flowerType, t, false, player.siCaiShen === true))
        waits++;
    }
    if (waits > 0 && (!bestTenpai || waits > bestTenpai.waits)) {
      bestTenpai = { tile, waits };
    }
  }
  if (bestTenpai)
    return bestTenpai.tile;
  let worst = candidates[0];
  let worstScore = Infinity;
  for (const tile of candidates) {
    const score = tileUsefulness(hand, tile, caishen) + Math.random() * 0.4;
    if (score < worstScore) {
      worstScore = score;
      worst = tile;
    }
  }
  return worst;
}
function botClaimDecision(state, option, tile) {
  const player = playerAt(state, option.seat);
  const caishen = state.caishen;
  if (option.canGang)
    return { claim: "gang" };
  const hand = player.hand.filter((t) => !isFlowerTile(state, t));
  const { counts } = splitWilds(hand, caishen);
  let pairs = 0;
  for (const count of counts.values())
    if (count >= 2)
      pairs++;
  const sevenPairsOriented = player.melds.length === 0 && pairs >= 4;
  if (option.canPeng && !sevenPairsOriented)
    return { claim: "peng" };
  for (const combo of option.chiCombos) {
    const rest = [...hand];
    for (const t of combo)
      rest.splice(rest.indexOf(t), 1);
    const meldsAfter = [
      ...player.melds,
      { type: "chi", tiles: [...combo, tile], fromSeat: null }
    ];
    const discardable = rest.filter((t) => t !== caishen && (t !== tile || player.melds.length === 3));
    for (const discard of new Set(discardable)) {
      const after = [...rest];
      after.splice(after.indexOf(discard), 1);
      const tenpai = PLAYABLE_TYPES.some((t) => t !== state.flowerType && canHuNow([...after, t], meldsAfter, caishen, state.flowerType, t, false, player.siCaiShen === true));
      if (tenpai)
        return { claim: "chi", chiTiles: combo };
    }
  }
  return { claim: "pass" };
}
function isBotControlled(player) {
  return player.isBot || player.auto;
}
function botDiscardTurn(state, seat) {
  const awaiting = state.awaiting;
  if (!awaiting || awaiting.kind !== "discard")
    return;
  const player = playerAt(state, seat);
  const caishen = state.caishen;
  if (!mustDiscardBeforeHu(state, seat) && canHuNow(player.hand, player.melds, caishen, state.flowerType, awaiting.drawnTile, awaiting.fromGang, player.siCaiShen === true)) {
    doHu(state, seat, awaiting.fromGang, awaiting.drawnTile);
    return;
  }
  const moDa = state.piao !== null && state.piao.seat !== seat;
  if (moDa && awaiting.drawnTile) {
    doDiscard(state, seat, awaiting.drawnTile);
    return;
  }
  const followTile = genQuanFollowTile(state, seat);
  if (followTile && followTile !== chiDiscardForbidden(state, seat)) {
    doDiscard(state, seat, followTile);
    return;
  }
  const gangs = selfGangOptions(state, seat);
  const pairs = (() => {
    const { counts } = splitWilds(player.hand, caishen);
    let n = 0;
    for (const count of counts.values())
      if (count >= 2)
        n++;
    return n;
  })();
  const gang = gangs.find((g) => !(g.kind === "angang" && player.melds.length === 0 && pairs >= 6));
  if (gang) {
    doSelfGang(state, seat, gang.tile);
    return;
  }
  doDiscard(state, seat, botChooseDiscard(state, seat));
}
function advance(state) {
  for (let iter = 0;iter < 1000; iter++) {
    if (state.phase === "dice") {
      const waitingHuman = state.players.some((p) => !isBotControlled(p) && !p.dice);
      if (waitingHuman)
        return;
      for (const player of state.players) {
        if (!player.dice)
          rollDice(state, player);
      }
      assignSeatsAndStart(state);
      continue;
    }
    if (state.phase !== "playing" || !state.awaiting)
      return;
    const awaiting = state.awaiting;
    if (awaiting.kind === "discard") {
      const player = playerAt(state, awaiting.seat);
      if (!isBotControlled(player))
        return;
      botDiscardTurn(state, awaiting.seat);
      continue;
    }
    if (awaiting.kind === "flowerGang") {
      const player = playerAt(state, awaiting.seat);
      if (!isBotControlled(player))
        return;
      doFlowerGang(state, awaiting.seat);
      continue;
    }
    let filledBot = false;
    const pengOption = awaiting.stage === "peng" ? awaiting.options.find((o) => o.canPeng || o.canGang) : undefined;
    for (const option of awaiting.options) {
      if (awaiting.responses[String(option.seat)])
        continue;
      if (pengOption && option.seat !== pengOption.seat)
        continue;
      const player = playerAt(state, option.seat);
      if (isBotControlled(player)) {
        respondClaim(state, option.seat, botClaimDecision(state, option, awaiting.tile));
        filledBot = true;
        break;
      }
    }
    if (filledBot || resolveClaims(state))
      continue;
    return;
  }
}

// build55/src/game.ts
import { writeFileSync, unlinkSync } from "node:fs";
import { join, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { createHash, randomUUID } from "node:crypto";
var BASE_DIR = dirname(fileURLToPath(import.meta.url));
var AVATAR_FILE_RE = /^avatar-[a-f0-9]{32}-\d+-[a-f0-9]{8}\.(jpg|png|webp)$/;
function avatarUrlFor(avatarKey) {
  return avatarKey && AVATAR_FILE_RE.test(avatarKey) ? `./${avatarKey}` : null;
}
var AVATAR_TYPES = {
  "image/jpeg": {
    ext: "jpg",
    magic: (b) => b[0] === 255 && b[1] === 216 && b[2] === 255
  },
  "image/png": {
    ext: "png",
    magic: (b) => b[0] === 137 && b[1] === 80 && b[2] === 78 && b[3] === 71
  },
  "image/webp": {
    ext: "webp",
    magic: (b) => b[0] === 82 && b[1] === 73 && b[2] === 70 && b[3] === 70 && b[8] === 87 && b[9] === 69 && b[10] === 66 && b[11] === 80
  }
};
function saveAvatarImage(key, dataBase64, mimeType) {
  const type = AVATAR_TYPES[mimeType];
  if (!type || !dataBase64 || dataBase64.length > 2800000) {
    throw new Error("这张图格式不支持，换一张试试");
  }
  const bytes = Buffer.from(dataBase64, "base64");
  if (bytes.length === 0 || bytes.length > 2000000 || !type.magic(bytes)) {
    throw new Error("这张图没读出来，换一张试试");
  }
  const hash = createHash("sha256").update(key).digest("hex").slice(0, 32);
  const fileName = `avatar-${hash}-${Date.now()}-${randomUUID().slice(0, 8)}.${type.ext}`;
  try {
    writeFileSync(join(BASE_DIR, fileName), bytes);
  } catch {
    throw new Error("头像没存上，再试一次");
  }
  return fileName;
}
function deleteAvatarImage(avatarKey) {
  if (!AVATAR_FILE_RE.test(avatarKey))
    return;
  try {
    unlinkSync(join(BASE_DIR, avatarKey));
  } catch {}
}
function applyAvatarToRooms(store, key, avatarKey) {
  for (const state of store.values()) {
    const player = state.players.find((p) => p.key === key);
    if (player)
      player.avatarKey = avatarKey;
  }
}
function myPlayer(state, key) {
  return state.players.find((p) => p.key === key) ?? null;
}
function requirePlayer(state, key) {
  const player = myPlayer(state, key);
  if (!player)
    throw new Error("你不在这个房间里");
  return player;
}
function buildView(state, key) {
  const me = myPlayer(state, key);
  const mySeat = me?.seat ?? null;
  const awaiting = state.awaiting;
  const revealHands = state.phase === "roundEnd";
  let myClaim = null;
  if (awaiting?.kind === "claim") {
    const mine = awaiting.options.find((o) => o.seat === mySeat);
    const pengOption = awaiting.options.find((o) => o.canPeng || o.canGang);
    const myTurnToDecide = awaiting.stage !== "peng" || pengOption?.seat === mySeat;
    if (mine && mySeat !== null && myTurnToDecide && !awaiting.responses[String(mySeat)]) {
      myClaim = {
        canPeng: mine.canPeng,
        canGang: mine.canGang,
        chiCombos: mine.chiCombos
      };
    }
  }
  const myDiscardTurn = awaiting?.kind === "discard" && mySeat !== null && awaiting.seat === mySeat;
  const myHu = myDiscardTurn && me !== null && state.caishen !== null && awaiting?.kind === "discard" && mySeat !== null && !mustDiscardBeforeHu(state, mySeat) ? canHuNow(me.hand, me.melds, state.caishen, state.flowerType, awaiting.drawnTile, awaiting.fromGang, me.siCaiShen === true) : false;
  let myWaits = [];
  let myBaotou = false;
  if (state.phase === "playing" && me !== null && me.openingDone !== false && state.caishen !== null) {
    let waitingHand = null;
    if (me.hand.length === 13 - 3 * me.melds.length) {
      waitingHand = me.hand;
    } else if (awaiting?.kind === "discard" && awaiting.seat === mySeat && awaiting.drawnTile !== null && me.hand.includes(awaiting.drawnTile)) {
      waitingHand = [...me.hand];
      waitingHand.splice(waitingHand.indexOf(awaiting.drawnTile), 1);
    }
    const tenpai = waitingHand ? tenpaiInfo(waitingHand, me.melds, state.caishen, state.flowerType, me.siCaiShen === true) : awaiting?.kind === "discard" && awaiting.seat === mySeat && mySeat !== null ? tenpaiAfterDiscard(me.hand, me.melds, state.caishen, state.flowerType, me.siCaiShen === true, chiDiscardForbidden(state, mySeat)) : { waits: [], baotou: false };
    const waits = tenpai.waits;
    if (waits.length > 0) {
      myBaotou = tenpai.baotou;
      const visible = new Map;
      const see = (tile) => visible.set(tile, (visible.get(tile) ?? 0) + 1);
      me.hand.forEach(see);
      for (const p of state.players) {
        p.melds.forEach((meld) => {
          if (meld.type === "angang" && p.key !== key)
            return;
          meld.tiles.forEach(see);
        });
        p.flowers.forEach(see);
      }
      (state.discardHistory ?? []).filter((record) => record.claimedBy === null).forEach((record) => see(record.tile));
      if (state.indicator)
        see(state.indicator);
      myWaits = waits.map((tile) => ({
        tile,
        remaining: Math.max(0, 4 - (visible.get(tile) ?? 0))
      }));
    }
  }
  const moDa = myDiscardTurn && state.piao !== null && state.piao.seat !== mySeat;
  const avatarUrls = state.players.map((p) => avatarUrlFor(p.avatarKey ?? null));
  return {
    code: state.code,
    phase: state.phase,
    round: state.round,
    maxRounds: matchRounds(state),
    liuJuCount: state.liuJuCount ?? 0,
    dealerSeat: state.dealerSeat,
    isHost: state.hostKey === key,
    mySeat,
    indicator: state.indicator,
    caishen: state.caishen,
    flowerType: state.flowerType,
    wallCount: state.wall.length,
    players: state.players.map((p, i) => ({
      name: p.name,
      avatarUrl: avatarUrls[i] ?? null,
      isBot: p.isBot,
      auto: p.auto,
      ready: state.phase === "roundEnd" ? isReady(p) : false,
      isMe: p.key === key,
      isHost: p.key !== null && p.key === state.hostKey,
      seat: p.seat,
      score: p.score,
      huCount: p.huCount ?? 0,
      bestRoundGain: p.bestRoundGain ?? 0,
      hand: revealHands || p.key === key ? p.hand : null,
      handCount: p.hand.length,
      melds: p.melds.map((meld) => meld.type === "angang" && !revealHands && p.key !== key ? { ...meld, tiles: meld.tiles.map(() => "?") } : meld),
      flowers: p.flowers,
      discards: p.discards,
      dice: p.dice,
      rollSeq: p.rollSeq ?? null
    })),
    turnSeat: state.turnSeat,
    awaitingKind: awaiting?.kind ?? null,
    awaitingSeat: awaiting?.kind === "discard" || awaiting?.kind === "flowerGang" ? awaiting.seat : null,
    flowerGangTile: awaiting?.kind === "flowerGang" ? awaiting.tile : null,
    drawnTile: myDiscardTurn && awaiting?.kind === "discard" ? awaiting.drawnTile : null,
    myForbiddenDiscard: myDiscardTurn && mySeat !== null ? chiDiscardForbidden(state, mySeat) : null,
    myHu,
    myWaits,
    myBaotou,
    myGangs: myDiscardTurn && mySeat !== null && !moDa ? selfGangOptions(state, mySeat) : [],
    moDa,
    claimTile: awaiting?.kind === "claim" ? awaiting.tile : null,
    claimFromSeat: awaiting?.kind === "claim" ? awaiting.discardSeat : null,
    myClaim,
    piao: state.piao,
    genQuan: state.phase === "playing" && state.genQuan?.alive ? {
      tile: state.genQuan.tile,
      nextSeat: state.genQuan.nextSeat,
      circles: state.genQuan.circles
    } : null,
    lastDiscard: state.lastDiscard,
    result: state.result ? { ...state.result, winningTile: state.result.winningTile ?? null } : null,
    log: state.log.slice(-10),
    events: (state.events ?? []).slice(-160).map((event) => ({
      seq: event.seq,
      kind: event.kind,
      seat: event.seat,
      tile: event.tile,
      tiles: event.tiles ?? null,
      action: event.action ?? null,
      text: event.text,
      dice: event.dice ?? null,
      doubleSeat: event.doubleSeat ?? null,
      wall: event.wall ?? null
    })),
    discardHistory: state.discardHistory ?? state.players.flatMap((p) => p.seat === null ? [] : p.discards.map((tile) => ({ seat: p.seat, tile, claimedBy: null }))),
    opening: (state.opening ?? []).map((record) => {
      const mine = mySeat !== null && record.seat === mySeat;
      return {
        seat: record.seat,
        initialHand: mine ? record.initialHand : null,
        initialCount: record.initialHand.length,
        done: record.done ?? true,
        batches: record.batches.map((batch) => ({
          flowers: batch.flowers,
          replacements: batch.replacements.map((tile) => mine ? tile : null)
        }))
      };
    })
  };
}
function mutate(store, code, fn) {
  const state = store.get(code);
  if (!state)
    throw new Error("房间不存在，检查一下房间号");
  fn(state);
  advance(state);
  return state;
}
var ok = { ok: true };
function cleanName(n) {
  const s = String(n ?? "").trim();
  if (!s)
    throw new Error("先填个昵称");
  if (s.length > 12)
    throw new Error("昵称太长了");
  return s;
}
function cleanCode(c) {
  const s = String(c ?? "").trim();
  if (!/^\d{6}$/.test(s))
    throw new Error("房间号是 6 位数字");
  return s;
}
function dispatch(store, profiles, key, action, args) {
  switch (action) {
    case "createRoom": {
      const name = cleanName(args.name);
      for (let i = 0;i < 50; i++) {
        const code = String(1e5 + Math.floor(Math.random() * 900000));
        if (store.has(code))
          continue;
        const maxRounds = args.maxRounds === 16 || args.maxRounds === null ? args.maxRounds : 8;
        store.set(code, newRoom(code, key, name, profiles.get(key) ?? null, maxRounds));
        return { code };
      }
      throw new Error("房间号生成失败，再试一次");
    }
    case "joinRoom": {
      const code = cleanCode(args.code);
      const name = cleanName(args.name);
      mutate(store, code, (state) => {
        const existing = myPlayer(state, key);
        if (existing) {
          existing.avatarKey = profiles.get(key) ?? null;
          existing.name = name;
          return;
        }
        if (state.phase !== "lobby")
          throw new Error("这局已经开始了，等下一局或换个房间");
        if (state.players.length >= 4)
          throw new Error("四个座位都满了，房主移走一个电脑后就能加入");
        state.players.push(makePlayer(key, name, false, profiles.get(key) ?? null));
        state.log.push(`${name} 加入了房间`);
      });
      return { code };
    }
    case "getRoom": {
      const state = store.get(cleanCode(args.code));
      if (!state)
        throw new Error("房间不存在，检查一下房间号");
      return { view: buildView(state, key) };
    }
    case "myRooms": {
      const rooms = [];
      for (const [code, state] of [...store.entries()].reverse()) {
        if (!state.players.some((p) => p.key === key))
          continue;
        rooms.push({ code, phase: state.phase, players: state.players.map((p) => p.name), round: state.round, maxRounds: matchRounds(state) });
        if (rooms.length >= 5)
          break;
      }
      return { rooms };
    }
    case "getMyAvatar":
      return { avatarUrl: avatarUrlFor(profiles.get(key) ?? null) };
    case "setAvatar": {
      const avatarKey = saveAvatarImage(key, String(args.dataBase64 ?? ""), String(args.mimeType ?? ""));
      const oldKey = profiles.get(key) ?? null;
      profiles.set(key, avatarKey);
      applyAvatarToRooms(store, key, avatarKey);
      if (oldKey && oldKey !== avatarKey && ![...profiles.values()].includes(oldKey))
        deleteAvatarImage(oldKey);
      return { avatarUrl: avatarUrlFor(avatarKey) };
    }
    case "clearAvatar": {
      const oldKey = profiles.get(key) ?? null;
      profiles.set(key, null);
      applyAvatarToRooms(store, key, null);
      if (oldKey && ![...profiles.values()].includes(oldKey))
        deleteAvatarImage(oldKey);
      return ok;
    }
    case "addBot": {
      const count = Math.min(3, Math.max(1, Number(args.count ?? 1) | 0));
      mutate(store, cleanCode(args.code), (state) => {
        if (state.hostKey !== key)
          throw new Error("只有房主能加电脑");
        if (state.players.length + count > 4)
          throw new Error("空位不够了");
        for (let i = 0;i < count; i++)
          addBot(state);
      });
      return ok;
    }
    case "removeBot":
      mutate(store, cleanCode(args.code), (state) => {
        if (state.hostKey !== key)
          throw new Error("只有房主能移走电脑");
        removeBot(state, String(args.name ?? ""));
      });
      return ok;
    case "startGame":
      mutate(store, cleanCode(args.code), (state) => {
        if (state.hostKey !== key)
          throw new Error("只有房主能开局");
        startGame(state);
      });
      return ok;
    case "rollDice":
      mutate(store, cleanCode(args.code), (state) => {
        if (args.forAll) {
          if (state.hostKey !== key)
            throw new Error("只有房主能替大家摇");
          for (const player of state.players)
            if (!player.dice && !player.isBot)
              rollDice(state, player);
        } else
          rollDice(state, requirePlayer(state, key));
      });
      return ok;
    case "act": {
      const state = mutate(store, cleanCode(args.code), (state) => {
        const player = requirePlayer(state, key);
        if (player.seat === null)
          throw new Error("还没定座位");
        const seat = player.seat;
        if (args.type === "discard") {
          if (!args.tile)
            throw new Error("选一张牌打出");
          doDiscard(state, seat, args.tile);
        } else if (args.type === "hu")
          doSelfHu(state, seat);
        else if (args.type === "gang") {
          if (!args.tile)
            throw new Error("选要杠的牌");
          doSelfGang(state, seat, args.tile);
        } else if (args.type === "flowerGang")
          doFlowerGang(state, seat);
        else {
          if (!args.claim)
            throw new Error("选吃、碰、杠或过");
          respondClaim(state, seat, { claim: args.claim, chiTiles: args.chiTiles });
        }
      });
      return { ok: true, view: buildView(state, key) };
    }
    case "nextRound":
      mutate(store, cleanCode(args.code), (state) => {
        const player = requirePlayer(state, key);
        if (player.seat === null)
          throw new Error("还没定座位");
        readyForNextRound(state, player.seat);
      });
      return ok;
    case "restartGame":
      mutate(store, cleanCode(args.code), (state) => {
        if (state.hostKey !== key)
          throw new Error("只有房主能重新开局");
        restartGame(state);
      });
      return ok;
    case "setAuto":
      mutate(store, cleanCode(args.code), (state) => {
        const target = args.seat !== null && args.seat !== undefined ? state.players.find((p) => p.seat === args.seat) : state.players.find((p) => p.name === args.playerName);
        if (!target || target.isBot)
          throw new Error("找不到这位玩家");
        if (target.key !== key && state.hostKey !== key)
          throw new Error("只能托管自己，房主可以托管别人");
        target.auto = !!args.auto;
        state.log.push(args.auto ? `${target.name} 开了托管` : `${target.name} 取消托管`);
        maybeStartNextRound(state);
      });
      return ok;
    case "leaveRoom":
      mutate(store, cleanCode(args.code), (state) => {
        const player = requirePlayer(state, key);
        if (state.phase === "lobby") {
          state.players = state.players.filter((p) => p.key !== key);
          state.log.push(`${player.name} 离开了房间`);
          if (state.hostKey === key) {
            const next = state.players.find((p) => !p.isBot);
            if (next?.key)
              state.hostKey = next.key;
          }
        } else {
          player.auto = true;
          state.log.push(`${player.name} 暂时离开，电脑托管`);
          maybeStartNextRound(state);
        }
      });
      return ok;
    default:
      throw new Error("未知操作");
  }
}

// build55/src/server.ts
var PORT = Number(process.env.PORT || 3000);
var BASE_DIR2 = dirname2(fileURLToPath2(import.meta.url));
var PUBLIC_DIR = BASE_DIR2;
var DATA_FILE = join2(BASE_DIR2, "rooms.json");
var PROFILES_FILE = join2(BASE_DIR2, "profiles.json");
var GATE_FILE = join2(BASE_DIR2, "gate.json");
var store = new Map;
try {
  if (existsSync(DATA_FILE)) {
    const raw = JSON.parse(readFileSync(DATA_FILE, "utf8"));
    for (const [code, state] of Object.entries(raw))
      store.set(code, state);
    console.log(`已恢复 ${store.size} 个房间`);
  }
} catch (e) {
  console.error("恢复房间数据失败，从空开始", e);
}
var profiles = new Map;
try {
  if (existsSync(PROFILES_FILE)) {
    const raw = JSON.parse(readFileSync(PROFILES_FILE, "utf8"));
    for (const [k, v] of Object.entries(raw)) {
      profiles.set(k, typeof v === "string" ? v : null);
    }
    console.log(`已恢复 ${profiles.size} 个头像设置`);
  }
} catch (e) {
  console.error("恢复头像数据失败，从空开始", e);
}
var PLAYERS_FILE = join2(BASE_DIR2, "players.json");
var playerRegistry = new Map;
try {
  if (existsSync(PLAYERS_FILE)) {
    const raw = JSON.parse(readFileSync(PLAYERS_FILE, "utf8"));
    for (const [k, v] of Object.entries(raw)) {
      if (v && typeof v === "object")
        playerRegistry.set(k, {
          name: typeof v.name === "string" ? v.name : null,
          avatarKey: typeof v.avatarKey === "string" ? v.avatarKey : null,
          firstSeen: Number(v.firstSeen) || 0,
          lastSeen: Number(v.lastSeen) || 0,
          games: Number(v.games) || 0
        });
    }
    console.log(`已恢复 ${playerRegistry.size} 位玩过的人`);
  }
} catch (e) {
  console.error("恢复玩家名单失败，从空开始", e);
}
var lastPlayersSave = 0;
function savePlayers() {
  lastPlayersSave = Date.now();
  try {
    writeFileSync2(PLAYERS_FILE, JSON.stringify(Object.fromEntries(playerRegistry)));
  } catch (e) {
    console.error("保存玩家名单失败", e);
  }
}
function touchPlayer(key, info = {}) {
  if (!key || typeof key !== "string")
    return;
  const now = Date.now();
  let rec = playerRegistry.get(key);
  let important = false;
  if (!rec) {
    rec = { name: null, avatarKey: null, firstSeen: now, lastSeen: now, games: 0 };
    playerRegistry.set(key, rec);
    important = true;
  }
  if (info.name && rec.name !== info.name) {
    rec.name = info.name;
    important = true;
  }
  if ("avatarKey" in info && rec.avatarKey !== (info.avatarKey ?? null)) {
    rec.avatarKey = info.avatarKey ?? null;
    important = true;
  }
  if (info.games) {
    rec.games = (rec.games || 0) + info.games;
    important = true;
  }
  if (!rec.firstSeen)
    rec.firstSeen = now;
  const stale = now - (rec.lastSeen || 0) > 60000;
  rec.lastSeen = now;
  if (important)
    savePlayers();
  else if (stale && now - lastPlayersSave > 30000)
    savePlayers();
}
(function seedPlayersFromRooms() {
  let seeded = false;
  for (const state of store.values()) {
    for (const p of state.players ?? []) {
      if (!p || p.isBot || !p.key)
        continue;
      const games = state.phase === "playing" || state.phase === "roundEnd" ? state.round || 0 : 0;
      const rec = playerRegistry.get(p.key);
      if (!rec) {
        playerRegistry.set(p.key, {
          name: p.name ?? null,
          avatarKey: p.avatarKey ?? profiles.get(p.key) ?? null,
          firstSeen: 0,
          lastSeen: 0,
          games
        });
        seeded = true;
      } else {
        if (p.name && rec.name !== p.name) {
          rec.name = p.name;
          seeded = true;
        }
        const av = p.avatarKey ?? profiles.get(p.key) ?? null;
        if (av && rec.avatarKey !== av) {
          rec.avatarKey = av;
          seeded = true;
        }
        if (games > (rec.games || 0)) {
          rec.games = games;
          seeded = true;
        }
      }
    }
  }
  for (const [k, av] of profiles.entries()) {
    if (!playerRegistry.has(k)) {
      playerRegistry.set(k, {
        name: null,
        avatarKey: av ?? null,
        firstSeen: 0,
        lastSeen: 0,
        games: 0
      });
      seeded = true;
    }
  }
  if (seeded)
    savePlayers();
})();
var AVATAR_FILE_RE2 = /^avatar-[a-f0-9]{32}-\d+-[a-f0-9]{8}\.(jpg|png|webp)$/;
function registryAvatarUrl(avatarKey) {
  return avatarKey && AVATAR_FILE_RE2.test(avatarKey) ? `./${avatarKey}` : null;
}
var INITIAL_GATE = { salt: "bf97edf2ad621bda357788af90196b84", passwordHash: "7f837267bd5a3a1356b6c735d52d63e4f5391b78d7fbb1163c1e8ba082d60d47", iterations: 120000, adminSalt: "ff0031cc156f6aa9a039dedfbc356fac", adminHash: "2ffa84a0f1b368fa1f51c7829b4bb398175159ceddc67b731ff527fac91b8370", adminIterations: 120000 };
var GATE_MAX_FAILURES = 10;
var GATE_LOCK_MS = 120000;
function validGateRow(v) {
  const hex = (s, n) => typeof s === "string" && s.length === n && /^[0-9a-f]+$/.test(s);
  return !!v && hex(v.salt, 32) && hex(v.passwordHash, 64) && hex(v.adminSalt, 32) && hex(v.adminHash, 64) && Number.isInteger(v.iterations) && v.iterations > 0 && Number.isInteger(v.adminIterations) && v.adminIterations > 0 && Number.isInteger(v.version) && v.version >= 1 && Number.isInteger(v.failedAttempts) && v.failedAttempts >= 0 && (v.lockedUntil === null || typeof v.lockedUntil === "number");
}
var gate = (() => {
  try {
    if (existsSync(GATE_FILE)) {
      const raw = JSON.parse(readFileSync(GATE_FILE, "utf8"));
      if (validGateRow(raw))
        return raw;
      console.error("进门密码数据不对，从初始密码开始");
    }
  } catch (e) {
    console.error("恢复进门密码失败，从初始密码开始", e);
  }
  return { ...INITIAL_GATE, version: 1, failedAttempts: 0, lockedUntil: null };
})();
function saveGate() {
  try {
    writeFileSync2(GATE_FILE, JSON.stringify(gate));
  } catch (e) {
    console.error("保存进门密码失败", e);
  }
}
if (!existsSync(GATE_FILE))
  saveGate();
function hashGatePassword(password, saltHex, iterations) {
  return pbkdf2Sync(password, Buffer.from(saltHex, "hex"), iterations, 32, "sha256").toString("hex");
}
function gateTokenFor() {
  return createHmac("sha256", Buffer.from(gate.passwordHash, "hex")).update(`anji-mahjong-gate:v${gate.version}`).digest("hex");
}
function timingSafeEqualHex(a, b) {
  const ba = Buffer.from(a), bb = Buffer.from(b);
  return ba.length === bb.length && timingSafeEqual(ba, bb);
}
function gateLockSeconds() {
  if (!gate.lockedUntil)
    return 0;
  return Math.max(0, Math.ceil((gate.lockedUntil - Date.now()) / 1000));
}
function verifyGatePassword(password, salt, expectedHash, iterations, wrongMessage) {
  const locked = gateLockSeconds();
  if (locked > 0)
    return `试错太多次了，等 ${locked} 秒再试`;
  const hash = hashGatePassword(password, salt, iterations);
  if (timingSafeEqualHex(hash, expectedHash)) {
    if (gate.failedAttempts !== 0 || gate.lockedUntil !== null) {
      gate.failedAttempts = 0;
      gate.lockedUntil = null;
      saveGate();
    }
    return null;
  }
  gate.failedAttempts += 1;
  if (gate.failedAttempts >= GATE_MAX_FAILURES) {
    gate.failedAttempts = 0;
    gate.lockedUntil = Date.now() + GATE_LOCK_MS;
    saveGate();
    return `试错太多次了，等 ${GATE_LOCK_MS / 1000} 秒再试`;
  }
  saveGate();
  return wrongMessage;
}
function requireGate(token) {
  if (!token || typeof token !== "string")
    throw new Error("请先输入进门密码");
  if (!timingSafeEqualHex(token, gateTokenFor())) {
    throw new Error("进门密码已更换，请重新输入密码");
  }
}
var gateFail = (message) => ({ ok: false, token: null, message });
function typedPassword(v) {
  return typeof v === "string" && v.length >= 1 && v.length <= 64 ? v : null;
}
var ACCOUNTS_FILE = join2(BASE_DIR2, "accounts.json");
var ACCOUNT_KEY_PREFIX = "account:";
var ACCOUNT_SESSION_MS = 180 * 24 * 60 * 60 * 1000;
var ACCOUNT_MAX_FAILURES = 10;
var ACCOUNT_LOCK_MS = 2 * 60 * 1000;
var accounts = new Map;
var accountSessions = new Map;
try {
  if (existsSync(ACCOUNTS_FILE)) {
    const raw = JSON.parse(readFileSync(ACCOUNTS_FILE, "utf8"));
    for (const [k, v] of Object.entries(raw?.accounts ?? {})) {
      if (v && typeof v.username === "string" && typeof v.salt === "string" && typeof v.passwordHash === "string") {
        accounts.set(k, {
          username: v.username,
          salt: v.salt,
          passwordHash: v.passwordHash,
          iterations: Number(v.iterations) || INITIAL_GATE.iterations,
          failedAttempts: Number(v.failedAttempts) || 0,
          lockedUntil: typeof v.lockedUntil === "number" ? v.lockedUntil : null,
          lastLoginAt: typeof v.lastLoginAt === "number" ? v.lastLoginAt : null
        });
      }
    }
    for (const [k, v] of Object.entries(raw?.sessions ?? {})) {
      if (v && typeof v.usernameLower === "string" && typeof v.expiresAt === "number" && v.expiresAt > Date.now() && accounts.has(v.usernameLower)) {
        accountSessions.set(k, {
          usernameLower: v.usernameLower,
          expiresAt: v.expiresAt
        });
      }
    }
    console.log(`已恢复 ${accounts.size} 个账号`);
  }
} catch (e) {
  console.error("恢复账号数据失败，从空开始", e);
}
function saveAccounts() {
  try {
    writeFileSync2(ACCOUNTS_FILE, JSON.stringify({
      accounts: Object.fromEntries(accounts),
      sessions: Object.fromEntries(accountSessions)
    }));
  } catch (e) {
    console.error("保存账号数据失败", e);
  }
}
function accountKeyOf(usernameLower) {
  return `${ACCOUNT_KEY_PREFIX}${usernameLower}`;
}
function sha256Hex(text) {
  return createHash2("sha256").update(text).digest("hex");
}
function createAccountSession(usernameLower) {
  const token = randomBytes(32).toString("hex");
  const now = Date.now();
  for (const [hash, session] of accountSessions) {
    if (session.expiresAt <= now)
      accountSessions.delete(hash);
  }
  accountSessions.set(sha256Hex(token), {
    usernameLower,
    expiresAt: now + ACCOUNT_SESSION_MS
  });
  saveAccounts();
  return token;
}
function revokeAccountSession(token) {
  if (typeof token !== "string" || !token)
    return;
  if (accountSessions.delete(sha256Hex(token)))
    saveAccounts();
}
function resolveAccountKey(token, guestKey) {
  if (!token)
    return guestKey;
  if (typeof token !== "string" || token.length > 128) {
    throw new Error("登录已过期，请重新登录");
  }
  const hash = sha256Hex(token);
  const session = accountSessions.get(hash);
  if (!session || session.expiresAt <= Date.now() || !accounts.has(session.usernameLower)) {
    if (session) {
      accountSessions.delete(hash);
      saveAccounts();
    }
    throw new Error("登录已过期，请重新登录");
  }
  return accountKeyOf(session.usernameLower);
}
function accountFailure(message) {
  return {
    ok: false,
    message,
    token: null,
    username: null,
    nickname: null,
    avatarUrl: null,
    gamesPlayed: 0
  };
}
function accountInfo(usernameLower) {
  const account = accounts.get(usernameLower);
  if (!account)
    return null;
  const key = accountKeyOf(usernameLower);
  const rec = playerRegistry.get(key);
  return {
    username: account.username,
    nickname: rec?.name || account.username,
    avatarUrl: registryAvatarUrl(profiles.get(key) ?? rec?.avatarKey ?? null),
    gamesPlayed: rec?.games || 0
  };
}
function accountSuccess(usernameLower, token) {
  const info = accountInfo(usernameLower);
  return {
    ok: true,
    message: null,
    token,
    username: info?.username ?? usernameLower,
    nickname: info?.nickname ?? usernameLower,
    avatarUrl: info?.avatarUrl ?? null,
    gamesPlayed: info?.gamesPlayed ?? 0
  };
}
function cleanUsername(v) {
  const s = typeof v === "string" ? v.trim() : "";
  return /^[A-Za-z0-9]{3,16}$/.test(s) ? s : null;
}
function cleanNickname(v) {
  const s = String(v ?? "").trim();
  if (!s)
    throw new Error("先填个昵称");
  if (s.length > 12)
    throw new Error("昵称太长了");
  return s;
}
function registerAccount(guestKey, args) {
  const username = cleanUsername(args?.username);
  if (!username)
    return accountFailure("账号用 3–16 位字母或数字");
  const password = args?.password;
  if (typeof password !== "string" || password.length < 6) {
    return accountFailure("密码至少 6 位");
  }
  if (password.length > 64) {
    return accountFailure("密码太长了，最多 64 位");
  }
  let nickname;
  try {
    nickname = cleanNickname(args?.nickname);
  } catch (e) {
    return accountFailure(e.message);
  }
  const usernameLower = username.toLowerCase();
  if (accounts.has(usernameLower)) {
    return accountFailure("这个账号已经有人用了，换一个账号名");
  }
  let currentKey = guestKey;
  if (args?.replaceToken) {
    try {
      currentKey = resolveAccountKey(args.replaceToken, guestKey);
    } catch {
      currentKey = guestKey;
    }
  }
  const currentRec = playerRegistry.get(currentKey);
  const carryAvatarKey = profiles.get(currentKey) ?? currentRec?.avatarKey ?? null;
  const fromGuest = !currentKey.startsWith(ACCOUNT_KEY_PREFIX);
  const carryGames = fromGuest ? currentRec?.games || 0 : 0;
  const carryLast = fromGuest ? currentRec?.lastSeen || 0 : 0;
  const salt = randomBytes(16).toString("hex");
  accounts.set(usernameLower, {
    username,
    salt,
    passwordHash: hashGatePassword(password, salt, INITIAL_GATE.iterations),
    iterations: INITIAL_GATE.iterations,
    failedAttempts: 0,
    lockedUntil: null,
    lastLoginAt: Date.now()
  });
  const key = accountKeyOf(usernameLower);
  profiles.set(key, carryAvatarKey);
  playerRegistry.set(key, {
    name: nickname,
    avatarKey: carryAvatarKey,
    firstSeen: Date.now(),
    lastSeen: carryLast,
    games: carryGames
  });
  if (fromGuest && currentRec && carryGames > 0) {
    currentRec.games = 0;
    currentRec.lastSeen = 0;
  }
  if (fromGuest) {
    for (const state of store.values()) {
      if (state.players.some((p) => p.key === key))
        continue;
      const seat = state.players.find((p) => p.key === currentKey);
      if (!seat)
        continue;
      seat.key = key;
      if (state.hostKey === currentKey)
        state.hostKey = key;
    }
  }
  revokeAccountSession(args?.replaceToken);
  const token = createAccountSession(usernameLower);
  savePlayers();
  return accountSuccess(usernameLower, token);
}
function loginAccount(args) {
  const username = cleanUsername(args?.username);
  const password = args?.password;
  if (!username || typeof password !== "string" || password.length < 1 || password.length > 64) {
    return accountFailure("账号或密码不对，再想想");
  }
  const usernameLower = username.toLowerCase();
  const account = accounts.get(usernameLower);
  if (!account) {
    hashGatePassword(password, "00".repeat(16), INITIAL_GATE.iterations);
    return accountFailure("账号或密码不对，再想想");
  }
  if (account.lockedUntil && account.lockedUntil > Date.now()) {
    const seconds = Math.ceil((account.lockedUntil - Date.now()) / 1000);
    return accountFailure(`试错太多次了，等 ${seconds} 秒再试`);
  }
  const hash = hashGatePassword(password, account.salt, account.iterations);
  if (!timingSafeEqualHex(hash, account.passwordHash)) {
    account.failedAttempts += 1;
    if (account.failedAttempts >= ACCOUNT_MAX_FAILURES) {
      account.failedAttempts = 0;
      account.lockedUntil = Date.now() + ACCOUNT_LOCK_MS;
      saveAccounts();
      return accountFailure(`试错太多次了，等 ${ACCOUNT_LOCK_MS / 1000} 秒再试`);
    }
    saveAccounts();
    return accountFailure("账号或密码不对，再想想");
  }
  account.failedAttempts = 0;
  account.lockedUntil = null;
  account.lastLoginAt = Date.now();
  revokeAccountSession(args?.replaceToken);
  const token = createAccountSession(usernameLower);
  return accountSuccess(usernameLower, token);
}
function logoutAccount(guestKey, args) {
  if (args?.accountToken) {
    try {
      const key = resolveAccountKey(args.accountToken, guestKey);
      if (key !== guestKey) {
        const rec = playerRegistry.get(key);
        const avatarKey = profiles.get(key) ?? rec?.avatarKey ?? null;
        profiles.set(guestKey, avatarKey);
        const guestRec = playerRegistry.get(guestKey);
        if (guestRec) {
          guestRec.name = rec?.name ?? guestRec.name;
          guestRec.avatarKey = avatarKey;
        } else {
          playerRegistry.set(guestKey, {
            name: rec?.name ?? null,
            avatarKey,
            firstSeen: Date.now(),
            lastSeen: 0,
            games: 0
          });
        }
        savePlayers();
      }
    } catch {}
    revokeAccountSession(args.accountToken);
  }
  return { ok: true };
}
function getAccount(guestKey, args) {
  if (!args?.accountToken)
    return accountFailure("还没登录");
  let key;
  try {
    key = resolveAccountKey(args.accountToken, guestKey);
  } catch {
    return accountFailure("登录已过期，请重新登录");
  }
  if (!key.startsWith(ACCOUNT_KEY_PREFIX)) {
    return accountFailure("登录已过期，请重新登录");
  }
  return accountSuccess(key.slice(ACCOUNT_KEY_PREFIX.length), null);
}
function updateNickname(guestKey, args) {
  const key = resolveAccountKey(args?.accountToken, guestKey);
  const name = cleanNickname(args?.name);
  const rec = playerRegistry.get(key);
  if (rec) {
    rec.name = name;
    rec.avatarKey = profiles.get(key) ?? rec.avatarKey;
  } else {
    playerRegistry.set(key, {
      name,
      avatarKey: profiles.get(key) ?? null,
      firstSeen: Date.now(),
      lastSeen: 0,
      games: 0
    });
  }
  savePlayers();
  for (const state of store.values()) {
    const player = state.players.find((p) => p.key === key);
    if (player)
      player.name = name;
  }
  return { ok: true };
}
function handleAction(key, action, args) {
  if (action === "checkGate") {
    const token = args?.token;
    return { ok: typeof token === "string" && token.length <= 128 && timingSafeEqualHex(token, gateTokenFor()) };
  }
  if (action === "unlockGate") {
    const password = typedPassword(args?.password);
    if (!password)
      return gateFail("先输入密码");
    const error = verifyGatePassword(password, gate.salt, gate.passwordHash, gate.iterations, "密码不对，再想想");
    if (error)
      return gateFail(error);
    return { ok: true, token: gateTokenFor(), message: null };
  }
  if (action === "changeGatePassword") {
    const oldPassword = typedPassword(args?.oldPassword);
    if (!oldPassword)
      return gateFail("先输入旧密码");
    const adminPassword = typedPassword(args?.adminPassword);
    if (!adminPassword)
      return gateFail("先输入管理密码");
    const newPassword = args?.newPassword;
    if (typeof newPassword !== "string" || newPassword.length < 4) {
      return gateFail("新密码至少 4 位");
    }
    if (newPassword.length > 32)
      return gateFail("新密码太长了，最多 32 位");
    const newAdminPassword = args?.newAdminPassword;
    if (newAdminPassword !== undefined && newAdminPassword !== null) {
      if (typeof newAdminPassword !== "string" || newAdminPassword.length < 4) {
        return gateFail("新管理密码至少 4 位");
      }
      if (newAdminPassword.length > 32) {
        return gateFail("新管理密码太长了，最多 32 位");
      }
    }
    const error = verifyGatePassword(oldPassword, gate.salt, gate.passwordHash, gate.iterations, "旧密码不对，再想想");
    if (error)
      return gateFail(error);
    const adminError = verifyGatePassword(adminPassword, gate.adminSalt, gate.adminHash, gate.adminIterations, "管理密码不对，只有房主本人能改密码");
    if (adminError)
      return gateFail(adminError);
    gate.salt = randomBytes(16).toString("hex");
    gate.iterations = INITIAL_GATE.iterations;
    gate.passwordHash = hashGatePassword(newPassword, gate.salt, gate.iterations);
    if (newAdminPassword) {
      gate.adminSalt = randomBytes(16).toString("hex");
      gate.adminIterations = INITIAL_GATE.adminIterations;
      gate.adminHash = hashGatePassword(newAdminPassword, gate.adminSalt, gate.adminIterations);
    }
    gate.version += 1;
    gate.failedAttempts = 0;
    gate.lockedUntil = null;
    saveGate();
    return { ok: true, token: gateTokenFor(), message: null };
  }
  if (action === "verifyAdminPassword" || action === "listPlayers") {
    const fail = (message) => action === "listPlayers" ? { ok: false, players: [], message } : { ok: false, message };
    try {
      requireGate(args?.gateToken);
    } catch (e) {
      return fail(e.message);
    }
    const adminPassword = typedPassword(args?.adminPassword);
    if (!adminPassword)
      return fail("先输入管理密码");
    const adminError = verifyGatePassword(adminPassword, gate.adminSalt, gate.adminHash, gate.adminIterations, action === "listPlayers" ? "管理密码不对，只有房主本人能看" : "管理密码不对，只有房主本人能进管理员界面");
    if (adminError)
      return fail(adminError);
    if (action === "verifyAdminPassword")
      return { ok: true, message: null };
    const players = [...playerRegistry.entries()].filter(([, r]) => (r.games || 0) > 0).map(([key, r]) => ({
      name: r.name || "没留昵称",
      account: key.startsWith(ACCOUNT_KEY_PREFIX) ? accounts.get(key.slice(ACCOUNT_KEY_PREFIX.length))?.username ?? key.slice(ACCOUNT_KEY_PREFIX.length) : null,
      avatarUrl: registryAvatarUrl(r.avatarKey ?? null),
      gamesPlayed: r.games || 0,
      lastPlayedAt: r.lastSeen || null
    })).sort((a, b) => (b.lastPlayedAt || 0) - (a.lastPlayedAt || 0) || b.gamesPlayed - a.gamesPlayed);
    return { ok: true, players, message: null };
  }
  requireGate(args?.gateToken);
  if (action === "registerAccount")
    return registerAccount(key, args);
  if (action === "loginAccount")
    return loginAccount(args);
  if (action === "logoutAccount")
    return logoutAccount(key, args);
  if (action === "getAccount")
    return getAccount(key, args);
  if (action === "updateNickname")
    return updateNickname(key, args);
  const effectiveKey = resolveAccountKey(args?.accountToken, key);
  const beforeRooms = new Map([...store.entries()].map(([code, s]) => [code, { phase: s.phase, round: s.round }]));
  const result = dispatch(store, profiles, effectiveKey, action, args);
  if (action === "createRoom" || action === "joinRoom") {
    touchPlayer(effectiveKey, {
      name: String(args?.name ?? "").trim() || null,
      avatarKey: profiles.get(effectiveKey) ?? null
    });
  } else if (action === "setAvatar" || action === "clearAvatar") {
    touchPlayer(effectiveKey, { avatarKey: profiles.get(effectiveKey) ?? null });
  } else if (args?.code && store.has(String(args.code).trim())) {
    const me = store.get(String(args.code).trim()).players.find((p) => p.key === effectiveKey);
    if (me)
      touchPlayer(effectiveKey, {
        name: me.name,
        avatarKey: me.avatarKey ?? profiles.get(effectiveKey) ?? null
      });
  } else if ((action === "myRooms" || action === "getMyAvatar") && playerRegistry.has(effectiveKey)) {
    touchPlayer(effectiveKey, {});
  }
  for (const [code, s] of store.entries()) {
    const b = beforeRooms.get(code);
    const started = s.phase === "playing" && (!b || b.phase !== "playing" || b.round !== s.round);
    if (started) {
      for (const p of s.players) {
        if (!p.isBot && p.key)
          touchPlayer(p.key, { name: p.name, avatarKey: p.avatarKey ?? null, games: 1 });
      }
    }
  }
  return result;
}
var saveTimer = null;
function scheduleSave() {
  if (saveTimer)
    return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    try {
      writeFileSync2(DATA_FILE, JSON.stringify(Object.fromEntries(store)));
      writeFileSync2(PROFILES_FILE, JSON.stringify(Object.fromEntries(profiles)));
    } catch (e) {
      console.error("保存房间失败", e);
    }
  }, 500);
}
var MIME = {
  ".html": "text/html; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".mp3": "audio/mpeg",
  ".webp": "image/webp",
  ".png": "image/png",
  ".jpg": "image/jpeg",
  ".svg": "image/svg+xml",
  ".woff2": "font/woff2",
  ".json": "application/json",
  ".ico": "image/x-icon"
};
function identity(req, res) {
  const cookie = String(req.headers.cookie || "");
  const m = cookie.match(/(?:^|;\s*)ajmj_id=([A-Za-z0-9-]+)/);
  if (m)
    return `web:${m[1]}`;
  const id = randomUUID2();
  res.setHeader("Set-Cookie", `ajmj_id=${id}; Path=/; Max-Age=31536000; SameSite=Lax`);
  return `web:${id}`;
}
var server = createServer((req, res) => {
  const url = new URL(req.url || "/", "http://localhost");
  const key = identity(req, res);
  if (req.method === "POST" && url.pathname === "/actions") {
    let body = "";
    req.on("data", (c) => {
      body += c;
      if (body.length > 4000000)
        req.destroy();
    });
    req.on("end", () => {
      res.setHeader("Content-Type", "application/json; charset=utf-8");
      try {
        const { action, args } = JSON.parse(body || "{}");
        const result = handleAction(key, String(action), args ?? {});
        if (![
          "getRoom",
          "myRooms",
          "getMyAvatar",
          "checkGate",
          "unlockGate",
          "changeGatePassword",
          "verifyAdminPassword",
          "listPlayers",
          "getAccount"
        ].includes(action))
          scheduleSave();
        res.end(JSON.stringify({ data: result }));
      } catch (e) {
        res.end(JSON.stringify({ error: e?.message || "出错了，再试一次" }));
      }
    });
    return;
  }
  let path = url.pathname === "/" ? "/index.html" : url.pathname;
  const file = normalize(join2(PUBLIC_DIR, path));
  const base = path.split("/").pop() || "";
  const blocked = [
    "rooms.json",
    "profiles.json",
    "gate.json",
    "players.json",
    "accounts.json",
    "server.js",
    "package.json",
    "Dockerfile"
  ].includes(base);
  if (blocked) {
    res.statusCode = 404;
    res.setHeader("Content-Type", "text/plain; charset=utf-8");
    res.end("not found");
    return;
  }
  if (!file.startsWith(PUBLIC_DIR) || !existsSync(file)) {
    const index = join2(PUBLIC_DIR, "index.html");
    res.setHeader("Content-Type", MIME[".html"]);
    res.end(readFileSync(index));
    return;
  }
  res.setHeader("Content-Type", MIME[extname(file)] || "application/octet-stream");
  res.setHeader("Cache-Control", path === "/index.html" ? "no-cache" : "public, max-age=86400");
  res.end(readFileSync(file));
});
server.listen(PORT, "0.0.0.0", () => {
  console.log(`安吉麻将已启动：http://localhost:${PORT}`);
  console.log("同一 WiFi 下的朋友可用本机局域网 IP 加端口访问；放到云服务器上后把网址发微信即可。");
});
