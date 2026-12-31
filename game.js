'use strict';

const canvas = document.getElementById('game');
const ctx = canvas.getContext('2d');
const $ = id => document.getElementById(id);

// 調整用の定数
const LANE = 2.2;        // レーンの間隔
const HALF = 3.6;        // 道の半幅
const GRAVITY = 32;
const JUMP_V = 11.5;
const PAD_V = 17;
const SUPER_PAD_V = 24;  // 大ジャンプ台
const START_SPEED = 20;
const MAX_SPEED = 34;
const FAR = 150;         // 描画する奥行き
const ITEM_RATE = 0.9;   // 足場にアイテムが出る確率
const FLY_BASE = 3;      // ペガサスの基本の高さ
const FLY_STEP = 1.5;    // 上矢印1回で上がる高さ
const FLY_MAX = 24;
const ZONES = {
  bonus:  { name: 'ボーナスステージ', time: 12, points: 5000 },
  heaven: { name: '天国ゾーン',       time: 0,  points: 3000 },
  under:  { name: '地底ゾーン',       time: 0,  points: 3000 },
};
const DASH_MULT = [1, 1.45, 1.8, 2.2];
const GEARS = [0.6, 0.9, 1.25, 1.6, 2.0];  // 車の速度段階
const BIG_WALL = 30;       // 車でしか壊せない壁(飛び越せない高さ)
const WALL_BONUS = 3000;
const HOMING_TIME = 20;    // ホーミング弾を撃てる秒数
const BOSSES = {
  1: { name: '地底人',     hp: 20, bonus: 20000, stay: 20 },
  2: { name: '地底人Lv2',  hp: 30, bonus: 50000, stay: 25 },
  3: { name: '地底人Lv3',  hp: 30, bonus: 100000, stay: 30 },
  4: { name: '地底人Lv4',  hp: 30, bonus: 200000, stay: 35 },
};
const BOSS_RETURN = 12;    // 去ってから戻るまでの秒数
const ITEMS = {
  star: { name: '無敵',     color: '#ffe45c', mark: '★',  time: 8 },
  dash: { name: '加速',     color: '#3dffb0', mark: '≫', time: 10 },
  car:  { name: '車',       color: '#ff6b4a', mark: '',    time: 20 },
  wing: { name: 'ペガサス', color: '#ffffff', mark: '',    time: 5 },
};

let W, H, focal, horizon;
function resize() {
  const dpr = Math.min(window.devicePixelRatio || 1, 2);
  W = window.innerWidth;
  H = window.innerHeight;
  canvas.width = W * dpr;
  canvas.height = H * dpr;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  focal = Math.min(W * 0.85, H * 0.9);
  horizon = H * 0.36;
}
window.addEventListener('resize', resize);
resize();

// ---------- 保存 ----------
let best = 0;
try { best = Number(localStorage.getItem('skyleap-best')) || 0; } catch (e) {}
$('best').textContent = best;

// ---------- 効果音 ----------
let audio = null;
let muted = false;
function beep(from, to, time, type = 'square', vol = 0.06) {
  if (muted || !audio) return;
  const osc = audio.createOscillator();
  const gain = audio.createGain();
  const t = audio.currentTime;
  osc.type = type;
  osc.frequency.setValueAtTime(from, t);
  osc.frequency.exponentialRampToValueAtTime(to, t + time);
  gain.gain.setValueAtTime(vol, t);
  gain.gain.exponentialRampToValueAtTime(0.001, t + time);
  osc.connect(gain).connect(audio.destination);
  osc.start(t);
  osc.stop(t + time);
}
$('mute').addEventListener('click', e => {
  muted = !muted;
  e.target.textContent = muted ? '♪ OFF' : '♪ ON';
  e.target.blur();
});

// ---------- 状態 ----------
let state = 'title';   // title / play / over
let p, speed, platforms, hurdles, coins, particles, cursor;
let items, power, nextZone, dashCount, starCount, wingCount, notice;
let zone, zoneTime, zoneCursor, zoneSeg, chainId, chainGot, chainsDone, bonusReady, trans;
let stockView = '';
let debugRun = false;      // デバッグ開始の回はベストスコアに残さない
let cars = 0, pending = null;
let homing = 0, firing = false, reload = 0, bossLevel = 1, rocks = [];
let boss, bossWait, bullets, flash = { text: '', time: 0 };
let score, bonus, combo, comboTimer, shake, overTime = 0, clock = 0;
const rand = (a, b) => a + Math.random() * (b - a);
const pick = () => Math.floor(Math.random() * 3) - 1;

function reset() {
  p = { x: 0, y: 0, z: 0, vy: 0, lane: 0, jumps: 0, grounded: true,
        coyote: 0, buffer: 0, alt: FLY_BASE, climb: 0, gear: 2, float: 0, glide: false, drill: false, falling: false, spin: 0 };
  speed = START_SPEED;
  platforms = [{ z0: -10, z1: 40, pad: false }];
  hurdles = [];
  coins = [];
  items = [];
  power = { star: 0, dash: 0, wing: 0, safe: 0, car: 0 };
  debugRun = false;
  cars = 0;
  homing = reload = bossWait = 0;
  firing = false;
  bossLevel = 1;
  rocks = [];
  boss = null;
  bullets = [];
  flash.time = 0;
  clearTimeout(pending && pending.id);
  pending = null;
  nextZone = 400;
  zone = 'sky';
  zoneTime = zoneCursor = 0;
  trans = null;
  dashCount = starCount = wingCount = notice = 0;
  zoneSeg = chainId = chainsDone = 0;
  chainGot = {};
  bonusReady = false;
  particles = [];
  cursor = 40;
  score = bonus = combo = comboTimer = shake = 0;
  $('power').textContent = '';
  showStock();
  generate();
}

// ---------- コース生成 ----------
function generate() {
  while (cursor < p.z + FAR) {
    const prev = platforms[platforms.length - 1];
    const gap = speed * (prev.pad === 2 ? 1.15 : prev.pad === 1 ? 0.8 : rand(0.28, 0.48));
    const lane = pick();
    // 穴の上のコイン(アーチ状)
    const height = prev.pad === 2 ? 7.5 : prev.pad === 1 ? 3.8 : 1.6;
    for (let i = 1; i <= 5; i++) {
      const t = i / 6;
      coins.push({ x: lane * LANE, z: cursor + gap * t, y: 0.8 + Math.sin(t * Math.PI) * height });
    }
    cursor += gap;

    const length = speed * rand(2, 3.2);
    const plat = { z0: cursor, z1: cursor + length, pad: 0 };
    const r = Math.random();
    plat.pad = r < 0.12 ? 2 : r < 0.3 ? 1 : 0;   // 2=大ジャンプ台
    if (plat.z0 > nextZone) {          // ペガサスの羽根連続エリア
      const x = pick() * LANE;
      addChain(x, plat.z0, ['star', 'dash', null]);
      // いったん途切れて、効果が切れるぎりぎりの距離に2段目
      const far = plat.z0 + speed * (0.4 + 8 * 1.1 + 2.2 * 4.75);
      for (let k = 0; k < 5; k++) {
        items.push({ type: 'wing', x, zone: true, second: true, heaven: k === 4,
                     y: FLY_BASE + (9 + k) * FLY_STEP + 0.8, z: far + speed * k * 1.1 });
      }
      nextZone = plat.z0 + speed * 45;
    } else if (Math.random() < ITEM_RATE) {
      const k = Math.random();
      items.push({ type: k < 0.65 ? 'dash' : k < 0.85 ? 'star' : 'wing',
                   x: pick() * LANE, y: Math.random() < 0.3 ? 5 : 1,   // 5は2段ジャンプで取る高さ
                   z: plat.z0 + speed * 0.4 });
    }
    platforms.push(plat);
    if (plat.pad && Math.random() < 0.5) {   // ジャンプ台の頂点に浮かぶアイテム
      const v = plat.pad === 2 ? SUPER_PAD_V : PAD_V;
      items.push({ type: Math.random() < 0.5 ? 'star' : 'dash', x: pick() * LANE,
                   y: v * v / (2 * GRAVITY) + 0.8, z: plat.z1 - 2.8 + v / GRAVITY * speed });
    }

    // ハードル(必ず1レーン以上は空ける)
    for (let z = plat.z0 + speed * (prev.pad === 2 ? 1.7 : prev.pad === 1 ? 1.4 : 1.1); z < plat.z1 - speed * 1.05; z += speed * 1.2) {
      const first = pick();
      hurdles.push({ x: first * LANE, z });
      if (Math.random() < 0.4) {
        const second = first === 1 ? -1 : first + 1;
        hurdles.push({ x: second * LANE, z });
      }
    }
    cursor += length;
  }
}

const platformAt = z => platforms.find(s => z >= s.z0 && z <= s.z1);

// 上へ上へと並ぶ羽根。無敵・加速は置くとしても隣の列に2個まで
function addChain(x, z0, patterns) {
  const type = patterns[Math.floor(Math.random() * patterns.length)];
  const id = ++chainId;
  const lane = Math.round(x / LANE);
  const sideX = (lane === 0 ? (Math.random() < 0.5 ? -1 : 1) : 0) * LANE;
  const height = k => k === 0 ? 1 : FLY_BASE + k * FLY_STEP + 0.8;
  for (let k = 0; k <= 8; k++) {
    items.push({ type: 'wing', x, zone: true, chain: id, y: height(k), z: z0 + speed * (0.4 + k * 1.1) });
    if (type && (k === 2 || k === 5)) {
      items.push({ type, x: sideX, y: height(k) + 0.7, z: z0 + speed * (0.4 + (k + 0.5) * 1.1) });
    }
  }
}

// ---------- 所持マーク ----------
const ICONS = {
  wing: '<svg viewBox="0 0 24 24"><path d="M2 5c9-1 17 1 20 4-2 1-4 1-6 1 2 1 3 1 4 2-2 2-4 2-7 2 1 1 2 2 3 2-3 3-9 3-11-1C3 12 3 8 2 5z"/></svg>',
  star: '★',
  dash: '≫',
};
function showStock() {
  const count = { wing: wingCount, star: starCount, dash: dashCount };
  let html = Object.keys(ICONS).map(k => {
    const n = count[k];
    let marks = '';
    for (let i = 0; i < 3; i++) marks += `<i class="${i < n ? 'on' : ''}">${ICONS[k]}</i>`;
    const left = Math.ceil(power[k] / ITEMS[k].time * 20) * 5;   // 残り時間
    return `<div class="${k} ${n >= 3 ? 'full' : ''}">${marks}${n > 3 ? `<b>+${n - 3}</b>` : ''}` +
           `<u style="width:${Math.min(100, left)}%"></u></div>`;
  }).join('');
  let carRow = '';
  if (cars > 0 || power.car > 0) {
    const left = Math.ceil(power.car / ITEMS.car.time * 20) * 5;
    carRow = `<div class="car"><i class="on">🚗</i><b>×${cars}</b><u style="width:${left}%"></u></div>`;
  }
  if (homing > 0) carRow += `<div class="homing"><i class="on">🎯</i><b>${Math.ceil(homing)}秒</b></div>`;
  $('car').classList.toggle('show', cars > 0 && power.car <= 0 && (power.wing <= 0 || zone === 'heaven') && state === 'play');
  $('shot').classList.toggle('show', !!boss && homing > 0 && state === 'play');
  html += carRow;
  if (html !== stockView) $('stock').innerHTML = stockView = html;
}

// ---------- ゾーン移動 ----------
function enterZone(name) {
  if (!trans) trans = { name, t: 0, done: false };   // 暗転してから切り替える
}

function switchZone(name) {
  zone = name;
  Object.assign(power, { star: 0, dash: 0, wing: 0, safe: 0 });   // 車の残り時間は持ち越す
  dashCount = starCount = wingCount = 0;
  zoneSeg = chainsDone = 0;
  chainGot = {};
  boss = null;
  bullets = [];
  rocks = [];
  bossWait = name === 'under' ? 6 : 0;   // 地底に入って6秒で地底人が出る
  Object.assign(p, { y: 0, vy: 0, alt: FLY_BASE, jumps: 0, grounded: true, climb: 0, float: 0,
                     falling: false, glide: false, drill: false });
  hurdles = []; coins = []; items = []; particles = [];
  if (name === 'sky') {
    platforms = [{ z0: p.z - 10, z1: p.z + speed * 3, pad: 0 }];
    cursor = p.z + speed * 3;
    nextZone = Math.max(nextZone, p.z + speed * 20);
    power.safe = 3;
    generate();
  } else {                              // 穴のない一本道
    platforms = [{ z0: p.z - 10, z1: 1e9, pad: 0 }];
    zoneTime = ZONES[name].time;
    zoneCursor = p.z + 20;
    bonus += ZONES[name].points;
    fillZone();
    beep(500, 2000, 0.9, 'triangle', 0.15);
  }
}

function fillZone() {
  while (zoneCursor < p.z + FAR) {
    if (zone === 'bonus') {             // 大きなコインがひたすら続く
      for (const lane of [-1, 0, 1]) coins.push({ x: lane * LANE, y: 1.1, z: zoneCursor, big: true });
      zoneCursor += 4;
    } else {
      fillSegment();
    }
  }
}

// 壁かハードル1列(1レーンは必ず空く)と、コイン・アイテム
function addRow(z) {
  const first = pick();
  if (!boss) {                          // ボス戦中は避け場所をふさがない
    hurdles.push({ x: first * LANE, z, tall: Math.random() < 0.6 });
    if (Math.random() < 0.5) hurdles.push({ x: (first === 1 ? -1 : first + 1) * LANE, z, tall: Math.random() < 0.6 });
  }
  for (let j = 0; j < 4; j++) coins.push({ x: pick() * LANE, y: 0.9, z: z + speed * (0.4 + j * 0.1) });
  if (Math.random() < 0.25) {
    items.push({ type: Math.random() < 0.5 ? 'dash' : 'star', x: pick() * LANE, y: 1, z: z + speed * 0.7 });
  }
}

// 天国・地底: 壁とアイテム、ときどき羽根の連続エリア
function fillSegment() {
  const z = zoneCursor;
  zoneSeg++;
  if (zone === 'heaven' && zoneSeg % 4 === 0) {   // 車でしか突き破れない壁
    hurdles.push({ x: 0, z: z + speed * 3, big: true });
    zoneCursor += speed * 5;
    return;
  }
  if (zoneSeg % 3 === 2) {
    addChain(pick() * LANE, z, zone === 'heaven' ? ['star'] : ['star', 'dash', null]);
    for (let d = 2.4; d < 15; d += 1.8) addRow(z + speed * d);   // 羽根の下の地面
    zoneCursor += speed * 16;
    return;
  }
  for (let i = 0; i < 3; i++) addRow(z + speed * (0.8 + i * 1.4));
  const k = Math.random();
  items.push({ type: k < 0.4 ? 'dash' : k < 0.7 ? 'star' : 'wing',
               x: pick() * LANE, y: Math.random() < 0.5 ? 5 : 1, z: z + speed * 4.4 });
  zoneCursor += speed * 5;
}

// ---------- 車 ----------
function startCar() {
  if (state !== 'play' || trans || p.drill || cars <= 0 || power.car > 0 || (power.wing > 0 && zone !== 'heaven')) return;
  if (power.wing > 0) {
    power.wing = 0;
    wingCount = 0;
    p.glide = true;
  }
  cars--;
  power.car = ITEMS.car.time;
  power.safe = Math.max(power.safe, 1);
  p.gear = 2;
  burst(p.x, p.y + 1, p.z, ITEMS.car.color, 50);
  shake = 0.3;
  beep(90, 600, 0.6, 'sawtooth', 0.12);
}

function shift(dir) {
  p.gear = Math.max(0, Math.min(GEARS.length - 1, p.gear + dir));
  beep(200 + p.gear * 80, 300 + p.gear * 120, 0.15, 'sawtooth', 0.07);
}

// ↓とジャンプの同時押しを判定する(車を持っている間だけ少し待つ)
function press(kind, action) {
  if (state !== 'play') return;
  if (cars <= 0 || power.car > 0 || (power.wing > 0 && zone !== 'heaven')) return action();
  if (pending) {
    clearTimeout(pending.id);
    const first = pending;
    pending = null;
    if (first.kind !== kind) return startCar();
    first.action();
  }
  pending = { kind, action, id: setTimeout(() => { pending = null; action(); }, 110) };
}
const keyKind = code => code === 'ArrowDown' ? 'down' : code === 'Space' || code === 'ArrowUp' ? 'jump' : null;
$('car').addEventListener('click', e => { e.target.blur(); startCar(); });

// ---------- 操作 ----------
function jump() {
  if (state !== 'play' || trans || p.drill) return;
  if (power.car > 0) p.buffer = 0.12;
  else if (power.wing > 0) {
    if (p.climb <= 0) return;         // 羽根1個につき1段だけ
    p.climb--;
    p.alt = Math.min(FLY_MAX, p.alt + FLY_STEP);
    beep(600, 900, 0.1, 'triangle', 0.08);
  } else {
    p.buffer = 0.12;
  }
}
function up() {
  if (state === 'play' && !trans && power.car > 0) shift(1);
  else jump();
}
function move(dir) {
  if (state !== 'play') return;
  p.lane = Math.max(-1, Math.min(1, p.lane + dir));
}
function dive() {
  if (state !== 'play') return;
  if (trans || p.drill) return;
  if (power.car > 0) return shift(-1);
  if (zone === 'heaven' && power.wing > 0 && wingCount >= 3 && starCount >= 2) {
    p.drill = true;                     // 雲を突き破って地上へ
    shake = 0.8;
    beep(400, 40, 0.8, 'sawtooth', 0.15);
  }
  else if (zone === 'sky' && power.wing > 0 && playerSize() === 2) {   // 道を突き破る
    p.drill = true;
    shake = 0.8;
    beep(400, 40, 0.8, 'sawtooth', 0.15);
  }
  else if (power.wing > 0) p.alt = Math.max(FLY_BASE, p.alt - FLY_STEP);
  else if (!p.grounded) p.vy = Math.min(p.vy, -18);
}

function start() {
  if (!audio) {
    const AC = window.AudioContext || window.webkitAudioContext;
    if (AC) audio = new AC();
  }
  if (audio) audio.resume();
  reset();
  state = 'play';
  $('overlay').classList.add('hidden');
}
$('start').addEventListener('click', e => { e.target.blur(); start(); });

window.addEventListener('keydown', e => {
  if (['Space', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'].includes(e.code)) e.preventDefault();
  if (e.repeat) return;
  if (state !== 'play') {
    const wait = state === 'over' && clock - overTime < 0.6;
    if ((e.code === 'Space' || e.code === 'Enter') && !wait && !$('debug').classList.contains('show')) start();
    return;
  }
  const kind = keyKind(e.code);
  if (kind) {
    // 車の運転中は ↑ で加速、スペースはジャンプ
    press(kind, kind === 'down' ? dive : e.code === 'ArrowUp' ? up : jump);
  }
  if (e.code === 'KeyB') setFiring(true);
  if (e.code === 'ArrowLeft') move(-1);
  if (e.code === 'ArrowRight') move(1);
});

let touch = null;
canvas.addEventListener('pointerdown', e => { touch = { id: e.pointerId, x: e.clientX, y: e.clientY, used: false }; });
canvas.addEventListener('pointermove', e => {
  if (!touch || touch.used) return;
  const dx = e.clientX - touch.x, dy = e.clientY - touch.y;
  if (Math.max(Math.abs(dx), Math.abs(dy)) < 30) return;
  touch.used = true;
  if (Math.abs(dx) > Math.abs(dy)) move(Math.sign(dx));
  else if (dy > 0) dive();
  else up();
});
window.addEventListener('pointerup', e => {
  if (!touch || e.pointerId !== touch.id) return;
  if (!touch.used) jump();
  touch = null;
});
window.addEventListener('pointercancel', () => { touch = null; });

// ---------- 地底人 ----------
function say(text) { flash = { text, time: 2.5 }; }

function shoot() {
  if (state !== 'play' || trans || !boss || homing <= 0 || reload > 0) return;
  reload = 0.18;
  // ばらつきを持たせて撃つ
  bullets.push({ x: p.x, y: p.y + 1, z: p.z + 1, vx: rand(-8, 8), vy: rand(-5, 8) });
  beep(900, 300, 0.1, 'square', 0.06);
}
function setFiring(on) { firing = on; if (on) shoot(); }
const shotButton = $('shot');
shotButton.addEventListener('pointerdown', e => { e.preventDefault(); setFiring(true); });
for (const type of ['pointerup', 'pointercancel', 'pointerleave']) {
  shotButton.addEventListener(type, () => setFiring(false));
}
shotButton.addEventListener('contextmenu', e => e.preventDefault());
window.addEventListener('keyup', e => { if (e.code === 'KeyB') setFiring(false); });
window.addEventListener('blur', () => setFiring(false));

function spawnBoss() {
  const info = BOSSES[bossLevel];
  boss = { level: bossLevel, hp: info.hp, stay: info.stay, x: 0, z: p.z + 18,
           timer: 2.5, mode: 'wait', lanes: [], hurt: 0, turn: 0 };
  hurdles = [];
  say(`${info.name}が現れた！`);
  beep(80, 40, 1.2, 'sawtooth', 0.15);
}

function removeBoss(wait) {
  boss = null;
  bullets = [];
  rocks = [];
  bossWait = wait;
}

// レベル2の土砂。今いるレーンともう1レーンに落ちる
function dropRocks() {
  const mine = Math.round(p.x / LANE);
  const others = [-1, 0, 1].filter(l => l !== mine);
  for (const lane of [mine, others[Math.floor(Math.random() * 2)]]) rocks.push({ lane, t: 1 });
  beep(120, 60, 0.6, 'triangle', 0.14);
}

// レベル3の念力。浮かせてビームの列へ運ぶので、逃げる時間が短くなる
function psychic(safe) {
  p.lane = safe === 0 ? (Math.random() < 0.5 ? -1 : 1) : 0;   // 安全な列の隣に置く
  p.float = 0.5;
  p.buffer = 0;
  boss.timer = 0.75;          // 通常の予告は1.1秒
  say('念力！すぐ逃げろ！');
  beep(1500, 200, 0.5, 'sine', 0.14);
  beep(90, 900, 0.45, 'sawtooth', 0.09);   // 放電音
}

// 攻撃を受けたとき。車があれば身代わりになる
function hitByBoss(reason) {
  if (power.car > 0) {
    power.car = 0;
    power.safe = 1.5;
    burst(p.x, p.y + 1, p.z, ITEMS.car.color, 50);
  } else {
    gameOver(reason);
  }
}

function updateBoss(dt) {
  reload -= dt;
  if (zone !== 'under') return;
  if (!boss) {
    if (bossWait > 0 && (bossWait -= dt) <= 0) spawnBoss();
    return;
  }
  const info = BOSSES[boss.level];
  const oldZ = boss.z;
  if (boss.level >= 3) {              // レベル3は左右、レベル4は前後左右に飛び回る
    boss.dash = (boss.dash || 0) - dt;
    if (boss.dash <= 0) {
      boss.dash = rand(0.3, 0.7);
      boss.goal = (boss.x > 0 ? -1 : 1) * rand(1.5, 5);
      boss.goalDepth = boss.level === 4 ? rand(11, 34) : 18;
    }
    boss.x += (boss.goal - boss.x) * Math.min(1, dt * 8);
    boss.depth = (boss.depth || 18) + ((boss.goalDepth || 18) - (boss.depth || 18)) * Math.min(1, dt * 5);
  } else {
    boss.x = Math.sin(clock * 1.3) * 1.5;
  }
  boss.z = p.z + (boss.depth || 18);
  boss.hurt -= dt;
  boss.stay -= dt;
  if (firing && homing > 0) {          // 押している間は連射し、残り時間が減る
    homing = Math.max(0, homing - dt);
    shoot();
  }

  // 予告 → ビーム(2レーン) → 休み
  boss.timer -= dt;
  if (boss.timer <= 0) {
    if (boss.mode === 'wait') {
      const safe = pick();
      boss.turn++;
      boss.melt = boss.level === 4 && boss.turn % 3 === 0;   // 3回に1回は全列溶解
      boss.lanes = [-1, 0, 1].filter(l => boss.melt || l !== safe);
      boss.mode = 'warn';
      boss.timer = 1.1;
      beep(400, 800, 0.3, 'square', 0.07);
      if (boss.melt) {
        say('全列溶解！ジャンプ！');
        beep(200, 900, 1, 'sawtooth', 0.1);
      } else if ((boss.level === 3 && boss.turn % 2 === 1) || (boss.level === 4 && boss.turn % 3 === 1)) {
        psychic(safe);
      }
    } else if (boss.mode === 'warn') {
      boss.mode = 'fire';
      boss.timer = boss.melt ? 0.2 : 0.5;
      shake = boss.melt ? 0.7 : 0.4;
      beep(1200, 100, 0.5, 'sawtooth', 0.12);
    } else {
      if (boss.stay <= 0) {            // 時間切れで去る
        say(`${info.name}は去っていった`);
        removeBoss(BOSS_RETURN);
        return;
      }
      boss.mode = 'wait';
      boss.timer = 1.5;
      if (boss.level >= 2) dropRocks();   // ビームの合間に土砂
    }
  }
  if (boss.melt && boss.mode === 'warn' && boss.timer <= 0.35 && flash.text !== '今だ！') say('今だ！');
  if (boss.mode === 'fire' && !invincible() &&
      (boss.melt ? p.y < 0.5 : boss.lanes.some(l => Math.abs(p.x - l * LANE) < 1.05))) {
    hitByBoss(boss.melt ? '溶けた道にのまれた！' : '地底人のビームに当たった！');
    if (state !== 'play') return;
  }

  for (const r of rocks) {
    r.t -= dt;
    if (r.t > 0) continue;
    r.done = true;
    shake = 0.35;
    burst(r.lane * LANE, 0.3, p.z + 0.5, '#b07a45', 30);
    // 飛んでいても当たる。防げるのは★の無敵だけ
    if (power.star <= 0 && Math.abs(p.x - r.lane * LANE) < 1.05) hitByBoss('土砂に埋まった！');
    if (state !== 'play') return;
  }
  rocks = rocks.filter(r => !r.done);

  for (const b of bullets) {           // ゆるく追いかける(外れることもある)
    const prevZ = b.z, t = Math.min(1, dt * (boss.level === 4 ? 1.8 : boss.level === 3 ? 2.5 : 4));
    b.z += (currentSpeed() + 50) * dt;
    b.x += b.vx * dt + (boss.x - b.x) * t;
    b.y += b.vy * dt + (2.8 - b.y) * t;
    if (prevZ < oldZ && b.z >= boss.z && Math.abs(b.x - boss.x) < 1.8 && Math.abs(b.y - 2.8) < 2) {
      b.hit = true;
      boss.hp--;
      boss.hurt = 0.12;
      burst(b.x, b.y, boss.z - 0.5, '#aaff66', 8);
      beep(220, 110, 0.08, 'square', 0.08);
    }
  }
  bullets = bullets.filter(b => !b.hit && b.z < boss.z + 12);
  if (boss.hp <= 0) {
    bonus += info.bonus;
    burst(boss.x, 3, boss.z - 1, '#ffe45c', 150);
    say(`${info.name}を倒した！ +${info.bonus}`);
    beep(300, 2400, 1.2, 'triangle', 0.18);
    shake = 0.8;
    const last = boss.level === 4;
    const next = last ? BOSS_RETURN * 2 : 4;
    bossLevel = last ? 1 : boss.level + 1;
    removeBoss(next);
  }
}

// ---------- 更新 ----------
function currentSpeed() {
  return speed * (power.car > 0 ? GEARS[p.gear] : power.wing > 0 ? 2.2 : DASH_MULT[Math.min(3, dashCount)]);
}
const invincible = () => power.wing > 0 || power.safe > 0;
const playerSize = () => power.star > 0 && starCount >= 2 ? 2 : 1;

function startMuteki() {
  starCount++;                       // 2個以上で巨大化
  power.star = ITEMS.star.time;
  power.safe = 1.5;
  shake = 0.3;
  beep(600, 1800, 0.5, 'square', 0.08);
}

function take(type) {
  if (type === 'star') startMuteki();
  if (type === 'wing') {
    if (power.wing <= 0) p.alt = FLY_BASE;
    wingCount++;
    p.climb = 1;
  }
  if (type === 'dash') {             // 3個ごとに無敵モード
    dashCount++;
    if (dashCount % 3 === 0) startMuteki();
  }
  if (type !== 'star') power[type] = ITEMS[type].time;
  burst(p.x, p.y + 1, p.z, ITEMS[type].color, 40);
  shake = 0.15;
  if (type === 'dash') beep(200, 1000, 0.3, 'sawtooth', 0.1);
  if (type === 'wing') beep(400, 2000, 0.8, 'triangle', 0.15);
}

function burst(x, y, z, color, n) {
  for (let i = 0; i < n; i++) {
    particles.push({ x, y, z, vx: rand(-4, 4), vy: rand(0, 6), vz: currentSpeed() + rand(-4, 4),
                     life: rand(0.3, 0.7), color });
  }
}

function gameOver(reason) {
  state = 'over';
  overTime = clock;
  shake = 0.5;
  beep(300, 50, 0.5, 'sawtooth', 0.12);
  const record = !debugRun && score > best;
  if (record) {
    best = score;
    try { localStorage.setItem('skyleap-best', best); } catch (e) {}
    $('best').textContent = best;
  }
  $('title').textContent = record ? 'NEW RECORD!' : 'GAME OVER';
  $('message').textContent = `${reason}\nスコア ${score}　/　距離 ${Math.floor(p.z)}m`;
  $('start').textContent = 'もう一度';
  $('overlay').classList.remove('hidden');
}

function update(dt) {
  shake = Math.max(0, shake - dt);
  flash.time -= dt;
  for (const q of particles) {
    q.life -= dt;
    q.vy -= 14 * dt;
    q.x += q.vx * dt; q.y += q.vy * dt; q.z += q.vz * dt;
  }
  particles = particles.filter(q => q.life > 0);
  if (state !== 'play') return;

  if (trans) {                          // 暗転中はゲームを止める
    trans.t += dt;
    if (!trans.done && trans.t >= 0.6) { trans.done = true; switchZone(trans.name); }
    if (trans.t >= 1.3) trans = null;
    return;
  }
  if (p.drill) {
    p.z += currentSpeed() * dt;
    p.y -= 18 * dt;
    burst(p.x, 0, p.z, zone === 'heaven' ? '#ffffff' : '#c8884a', 4);
    if (p.y < -5) enterZone(zone === 'heaven' ? 'sky' : 'under');
    return;
  }
  if (zone === 'bonus') {
    zoneTime -= dt;
    if (zoneTime <= 0) enterZone('sky');
  }

  speed = Math.min(MAX_SPEED, speed + 0.22 * dt);
  if (zone === 'under' && starCount >= 1 && dashCount >= 1) {
    if (--starCount === 0) power.star = 0;
    if (--dashCount === 0) power.dash = 0;
    cars++;
    beep(300, 1200, 0.5, 'square', 0.1);
  }
  const prevZ = p.z, prevY = p.y;
  const wasFlying = power.wing > 0, wasDriving = power.car > 0;
  for (const k in power) power[k] = Math.max(0, power[k] - dt);
  notice -= dt;
  if (wasDriving && power.car <= 0) power.safe = Math.max(power.safe, 1.5);
  if (power.dash <= 0) dashCount = 0;
  if (power.star <= 0) starCount = 0;
  if (power.wing <= 0) wingCount = 0;
  if (power.star > 0) power.safe = 1.5;
  if (wasFlying && power.wing <= 0) p.glide = true;
  if (p.glide) power.safe = Math.max(power.safe, 1);
  // 穴の上では無敵を切らさない
  if (power.safe > 0 && (!platformAt(p.z) || !platformAt(p.z + currentSpeed() * 0.5))) power.safe = Math.max(power.safe, 0.4);
  p.z += currentSpeed() * dt;
  p.x += (p.lane * LANE - p.x) * Math.min(1, dt * (p.float > 0 ? 7 : 14));

  p.coyote = p.grounded ? 0.1 : p.coyote - dt;
  p.buffer -= dt;
  if (p.buffer > 0 && !p.falling && power.wing <= 0) {
    if (p.coyote > 0) {              // 1段目(車は小さめの1段だけ)
      p.vy = JUMP_V * (power.car > 0 ? 0.8 : 1); p.jumps = power.car > 0 ? 2 : 1; p.grounded = false; p.coyote = 0; p.buffer = 0;
      beep(300, 700, 0.15);
    } else if (p.jumps < 2) {        // 2段目
      p.vy = JUMP_V * 0.95; p.jumps = 2; p.buffer = 0; p.spin = Math.PI * 2;
      burst(p.x, p.y, p.z, '#bff4ff', 14);
      beep(500, 1100, 0.18);
    }
  }

  const flying = power.wing > 0;
  if (flying) {
    p.vy = 0; p.falling = false; p.jumps = 1; p.glide = false;
    p.y += (p.alt - p.y) * Math.min(1, dt * 8);
    burst(p.x, p.y + 0.5, p.z, '#ffffff', 1);
  } else if (p.float > 0) {           // 念力で浮かされている
    p.float -= dt;
    p.vy = 0; p.jumps = 1;
    p.y += (2 - p.y) * Math.min(1, dt * 10);
  } else {
    // 加速中は滞空時間を短くして、跳びすぎを防ぐ
    // 車は速度を上げるほど遠くへ跳べる
    const k = power.car > 0 ? 1 : Math.max(1, currentSpeed() / speed * 0.75);
    p.vy -= GRAVITY * dt * k;
    if (p.glide) p.vy = Math.max(p.vy, -14);
    p.y += p.vy * dt * k;
  }
  p.spin = Math.max(0, p.spin - dt * 14);

  const ground = platformAt(p.z);
  const wasGrounded = p.grounded;
  p.grounded = false;
  const bridge = !flying && power.safe > 0;   // 無敵中は穴の上も走れる
  if ((ground || bridge) && !p.falling && p.y <= 0 && prevY >= -0.4 && p.vy <= 0) {
    if (!wasGrounded && p.vy < -5) {
      burst(p.x, 0.1, p.z, '#ffffff', 12);
      beep(160, 80, 0.08, 'triangle', 0.12);
      shake = 0.08;
    }
    p.y = 0; p.vy = 0; p.jumps = 0; p.grounded = true; p.glide = false;
    if (ground && ground.pad && p.z > ground.z1 - 3) {
      p.vy = (ground.pad === 2 ? SUPER_PAD_V : PAD_V) * (power.car > 0 ? 0.6 : 1); p.jumps = power.car > 0 ? 2 : 1; p.grounded = false;
      burst(p.x, 0.2, p.z, '#ffe45c', 30);
      beep(200, 1400, 0.4, 'sawtooth', 0.1);
      shake = 0.2;
    }
  } else if (p.y < -0.4 && !p.falling) {
    if (power.car > 0) {             // 車だけが消える
      power.car = 0;
      power.safe = 1.5;
      p.y = -0.4; p.vy = PAD_V; p.jumps = 1;
      burst(p.x, 0, p.z, ITEMS.car.color, 50);
      beep(500, 60, 0.6, 'sawtooth', 0.12);
    } else if (invincible()) {              // 無敵中は穴から跳ね返る
      p.y = -0.4; p.vy = PAD_V; p.jumps = 1;
      burst(p.x, 0, p.z, '#ffe45c', 20);
      beep(250, 900, 0.25);
    } else {
      p.falling = true;
    }
  }

  for (const h of hurdles) {
    if (h.big) {                       // 3レーンをふさぐ大壁(飛んでも越えられない)
      if (!h.broken && h.z > prevZ - 0.3 && h.z < p.z + 0.3) {
        h.broken = true;
        shake = 0.6;
        if (power.car <= 0) { enterZone('sky'); continue; }   // 車がないと地上へ
        burst(p.x, p.y + 1, p.z, '#ffe45c', 80);
        beep(150, 40, 0.6, 'sawtooth', 0.15);
        bonus += WALL_BONUS;
        let text = `壁突破 +${WALL_BONUS}`;
        if (power.star > 0) {          // 無敵がホーミング弾に変わる
          power.star = 0;
          starCount = 0;
          power.safe = 1.5;
          homing += HOMING_TIME;
          text += '　ホーミング弾GET';
        }
        say(text);
      }
      continue;
    }
    if (h.z > prevZ - 0.3 && h.z < p.z + 0.3 && Math.abs(h.x - p.x) < 1.1 * playerSize() && p.y < (h.tall ? 2.2 : 0.9) && !p.falling) {
      if (power.car > 0) {           // 車は乗り越える
        if (p.grounded) { p.y = h.tall ? 1.2 : 0.5; p.vy = 7; p.grounded = false; p.coyote = 0; }
        continue;
      }
      if (invincible()) {            // 無敵中はハードルを壊す
        h.broken = true;
        bonus += 50;
        burst(h.x, 0.6, h.z, '#ff5c7a', 20);
        beep(500, 100, 0.15, 'sawtooth', 0.09);
        continue;
      }
      burst(p.x, p.y + 0.8, p.z, '#ff5c7a', 40);
      gameOver(h.tall ? '壁に激突！' : 'ハードルに激突！');
      return;
    }
  }

  updateBoss(dt);
  if (state !== 'play') return;

  for (const it of items) {
    if (it.type === 'wing' && power.car > 0) continue;   // 車は飛べない
    if (it.z > prevZ - 1 && it.z < p.z + 1 && Math.abs(it.x - p.x) < 1.2 * playerSize() &&
        Math.abs(it.y - (p.y + 0.8 * playerSize())) < 1.6 * playerSize()) {
      it.got = true;
      take(it.type);
      if (it.heaven) enterZone('heaven');
      if (it.chain) {                   // 連続エリアを取り切った数
        chainGot[it.chain] = (chainGot[it.chain] || 0) + 1;
        if (chainGot[it.chain] === 9 && ++chainsDone >= 2 && zone === 'under') enterZone('sky');
      }
    }
  }

  comboTimer -= dt;
  if (comboTimer <= 0) combo = 0;
  for (const c of coins) {
    if (!c.got && c.z > prevZ - 0.8 && c.z < p.z + 0.8 &&
        (flying || (Math.abs(c.x - p.x) < 1.1 * playerSize() && Math.abs(c.y - (p.y + 0.8)) < 1.3 * playerSize()))) {
      c.got = true;
      combo++;
      comboTimer = 2.5;
      bonus += (c.big ? 50 : 10) * Math.min(8, 1 + Math.floor(combo / 5));
      burst(c.x, c.y, c.z, '#ffe45c', 6);
      const f = 700 + Math.min(combo, 20) * 50;
      beep(f, f * 1.5, 0.09, 'sine', 0.1);
    }
  }

  showStock();
  if (zone === 'sky' && wingCount >= 3 && starCount >= 3 && dashCount >= 3) bonusReady = true;
  if (bonusReady && zone === 'sky' && !trans && p.grounded && power.wing <= 0) {
    bonusReady = false;
    enterZone('bonus');
  }

  score = Math.floor(p.z) + bonus;
  $('score').textContent = score;
  $('combo').textContent = combo > 1 ? `${combo} COMBO` : '';

  const info = [];
  if (power.car > 0) info.push(`車 ${Math.ceil(power.car)}　速度${p.gear + 1}/5`);
  else if (cars > 0 && (power.wing <= 0 || zone === 'heaven')) info.push('↓＋ジャンプで車');
  if (boss) info.push(`${BOSSES[boss.level].name} ${Math.max(0, Math.ceil(boss.stay))}秒　` + (homing > 0 ? 'B長押しで連射！' : '弾がない！よけろ'));
  if (hurdles.some(h => h.big && !h.broken && h.z > p.z && h.z - p.z < speed * 5)) info.push('⚠ 車でしか壊せない大壁！');
  if (power.wing > 0) info.push(`ペガサス ${Math.ceil(power.wing)}${p.climb > 0 ? '（↑で1段上昇）' : ''}`);
  if (power.dash > 0) info.push(`加速×${dashCount} ${Math.ceil(power.dash)}`);
  if (power.star > 0) info.push(`${starCount >= 2 ? '巨大無敵' : '無敵'} ${Math.ceil(power.star)}`);
  const ahead = items.find(i => i.zone && i.z > p.z && i.z - p.z < speed * 5);
  if (ahead) notice = 0.5;
  if (notice > 0) info.push(ahead && ahead.second ? '天国への羽根！' : '羽根の連続エリア！');
  if (zone === 'bonus') info.push(`${ZONES[zone].name} ${Math.ceil(zoneTime)}`);
  else if (zone === 'heaven') info.push(power.wing > 0 && wingCount >= 3 && starCount >= 2 ? '↓で地上へ戻れる！' : '地上へ: 翼×3・★×2で↓');
  else if (zone === 'under') info.push(`地上へ: 羽根の連続を取り切る ${chainsDone}/2`);
  else if (bonusReady) info.push('着地でボーナス！');
  else if (power.wing > 0 && playerSize() === 2) info.push('↓で地面を突き破れ！');
  $('power').textContent = info.join('　');

  if (p.y < -8) { gameOver('奈落へ落下！'); return; }

  platforms = platforms.filter(s => s.z1 > p.z - 12);
  hurdles = hurdles.filter(h => !h.broken && h.z > p.z - 8);
  items = items.filter(i => !i.got && i.z > p.z - 8);
  coins = coins.filter(c => !c.got && c.z > p.z - 8);
  if (zone === 'sky') generate();
  else fillZone();
}

// ---------- 描画 ----------
let camX = 0, camY = 3.6, camZ = -6;

function project(x, y, z) {
  const d = Math.max(0.6, z - camZ);
  const s = focal / d;
  return { x: W / 2 + (x - camX) * s, y: horizon + (camY - y) * s, s, d };
}

function poly(points, color) {
  ctx.fillStyle = color;
  ctx.beginPath();
  points.forEach((q, i) => i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y));
  ctx.closePath();
  ctx.fill();
}

// 道の上の四角形
function quad(x0, x1, z0, z1, color, y = 0) {
  z0 = Math.max(z0, camZ + 1);
  z1 = Math.min(z1, camZ + FAR);
  if (z1 <= z0) return;
  poly([project(x0, y, z0), project(x1, y, z0), project(x1, y, z1), project(x0, y, z1)], color);
}

function drawZoneSky() {
  const colors = { bonus: ['#02010f', '#1d0b45', '#06021a'],
                   heaven: ['#7cc8ff', '#fff6cf', '#d8efff'],
                   under: ['#120804', '#5a2a12', '#1a0b05'] }[zone];
  const g = ctx.createLinearGradient(0, 0, 0, H);
  colors.forEach((c, i) => g.addColorStop([0, 0.36, 1][i], c));
  ctx.fillStyle = g;
  ctx.fillRect(-20, -20, W + 40, H + 40);
  if (zone === 'bonus') {               // 星空
    for (let i = 0; i < 90; i++) {
      ctx.fillStyle = `rgba(255,240,180,${0.4 + 0.6 * Math.abs(Math.sin(clock * 3 + i))})`;
      ctx.fillRect((i * 137.5) % W, (i * 89.3) % H, 3, 3);
    }
  } else if (zone === 'heaven') {       // 光の筋
    ctx.fillStyle = 'rgba(255,255,230,.3)';
    for (let i = 0; i < 9; i++) {
      const a = i * 0.7 + clock * 0.15;
      ctx.beginPath();
      ctx.moveTo(W / 2, horizon);
      ctx.lineTo(W / 2 + Math.cos(a) * W * 2, horizon + Math.sin(a) * W * 2);
      ctx.lineTo(W / 2 + Math.cos(a + 0.2) * W * 2, horizon + Math.sin(a + 0.2) * W * 2);
      ctx.fill();
    }
  } else {                              // 鍾乳石と水晶
    for (let i = 0; i < 16; i++) {
      const x = (i / 15) * W, len = H * (0.06 + ((i * 7) % 5) * 0.03);
      poly([{ x: x - 30, y: -20 }, { x: x + 30, y: -20 }, { x, y: len }], '#2b140a');
    }
    for (let i = 0; i < 12; i++) {
      const z = 70 - ((camZ + i * 23) % 70) + 4, s = focal / z;
      const x = W / 2 + ((i % 2 ? 7 : -7) - camX) * s, y = horizon + (camY + 1) * s;
      poly([{ x: x - s, y }, { x, y: y - 3 * s }, { x: x + s, y }], i % 3 ? '#4dfff0' : '#d27bff');
    }
  }
}

function drawSky() {
  if (zone !== 'sky') return drawZoneSky();
  const g = ctx.createLinearGradient(0, 0, 0, H);
  g.addColorStop(0, '#2457c9');
  g.addColorStop(0.36, '#ffc4a3');
  g.addColorStop(1, '#3b7bd1');
  ctx.fillStyle = g;
  ctx.fillRect(-20, -20, W + 40, H + 40);

  ctx.fillStyle = 'rgba(255,244,200,.9)';
  ctx.beginPath();
  ctx.arc(W / 2, horizon - 20, Math.min(W, H) * 0.09, 0, Math.PI * 2);
  ctx.fill();

  // 流れる雲
  ctx.fillStyle = 'rgba(255,255,255,.55)';
  for (let i = 0; i < 14; i++) {
    const z = 80 - ((camZ * 0.35 + i * 37) % 80) + 4;
    const s = focal / z;
    const x = W / 2 + (((i * 53) % 90) - 45 - camX * 0.3) * s;
    const y = horizon + (i % 3 === 0 ? -9 : 11) * s;
    ctx.beginPath();
    ctx.ellipse(x, y, 4 * s, 1.1 * s, 0, 0, Math.PI * 2);
    ctx.fill();
  }
}

function drawPlatform(s) {
  const near = Math.max(s.z0, camZ + 1);
  if (s.z1 <= near || near > camZ + FAR) return;
  if (zone === 'heaven') {              // 雲の道
    const top = Math.floor((camZ + FAR) / 2.5) * 2.5;
    for (let z = top; z > camZ + 1; z -= 2.5) {
      for (const x of [-2.4, 0, 2.4]) {
        const q = project(x, -0.35, z + (x ? 1.2 : 0));
        ctx.fillStyle = x ? '#e4f1ff' : '#ffffff';
        ctx.beginPath();
        ctx.ellipse(q.x, q.y, 1.9 * q.s, 0.6 * q.s, 0, 0, Math.PI * 2);
        ctx.fill();
      }
    }
    return;
  }
  // 側面の厚み
  quad(-HALF, HALF, s.z0, s.z1, '#2a2f6b', -0.7);
  for (const side of [-HALF, HALF]) {
    const far = Math.min(s.z1, camZ + FAR);
    poly([project(side, 0, near), project(side, 0, far), project(side, -0.7, far), project(side, -0.7, near)], '#3b3f8f');
  }
  if (s.z0 > camZ + 1) {
    poly([project(-HALF, 0, s.z0), project(HALF, 0, s.z0), project(HALF, -0.7, s.z0), project(-HALF, -0.7, s.z0)], '#4a4fae');
  }
  // 路面の縞
  const step = 4;
  for (let z = Math.floor(near / step) * step; z < Math.min(s.z1, camZ + FAR); z += step) {
    const even = Math.abs(z / step) % 2 === 0;
    const color = zone === 'bonus' ? (even ? '#ffd84d' : '#e8a900')
      : zone === 'under' ? (even ? '#8a5a36' : '#74482a')
      : (even ? '#eef3ff' : '#d3ddff');
    quad(-HALF, HALF, Math.max(z, s.z0), Math.min(z + step, s.z1), color);
  }
  for (const x of [-LANE / 2, LANE / 2]) quad(x - 0.04, x + 0.04, s.z0, s.z1, zone === 'sky' ? '#9fb0ee' : '#fff2b0');
  for (const x of [-HALF, HALF - 0.25]) quad(x, x + 0.25, s.z0, s.z1, '#21d4c8');
  if (s.pad) {
    quad(-HALF, HALF, s.z1 - 3, s.z1, s.pad === 2 ? '#9b35e8' : '#ff9f1c');
    for (let i = 0; i < 3; i++) {
      const z = s.z1 - 2.8 + i + ((clock * 3) % 1) * 0.4;
      quad(-HALF + 0.4, HALF - 0.4, z, z + 0.3, s.pad === 2 ? '#7df9ff' : '#ffe45c');
    }
  }
}

function drawHurdle(h) {
  if (h.big) {
    const a = project(-HALF, BIG_WALL, h.z), b = project(HALF, 0, h.z);
    const w = b.x - a.x, t = b.y - a.y, unit = t / BIG_WALL;
    ctx.fillStyle = '#7a3ea8';
    ctx.fillRect(a.x, a.y, w, t);
    ctx.fillStyle = '#b47ae0';
    for (let r = 0; r < 30; r++) {
      for (let c = 0; c < 5; c++) ctx.fillRect(a.x + w * (0.01 + c * 0.2), b.y - unit * (r + 0.9), w * 0.18, unit * 0.8);
    }
    ctx.fillStyle = '#ffe45c';
    ctx.font = `bold ${unit * 1.5}px sans-serif`;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText('CAR ONLY', a.x + w / 2, b.y - unit * 2.5);
    return;
  }
  if (h.tall) {                          // 壁
    const a = project(h.x - 1, 2.2, h.z), b = project(h.x + 1, 0, h.z);
    const w = b.x - a.x, t = b.y - a.y;
    ctx.fillStyle = zone === 'heaven' ? '#c9a640' : '#4b3a32';
    ctx.fillRect(a.x, a.y, w, t);
    ctx.fillStyle = zone === 'heaven' ? '#fff0b0' : '#7d665a';
    for (let r = 0; r < 4; r++) {
      for (let c = 0; c < 2; c++) ctx.fillRect(a.x + w * (0.04 + c * 0.5), a.y + t * (0.04 + r * 0.25), w * 0.42, t * 0.17);
    }
    return;
  }
  const a = project(h.x - 0.9, 0.9, h.z), b = project(h.x + 0.9, 0, h.z);
  const w = b.x - a.x, t = b.y - a.y;
  ctx.fillStyle = '#e8305f';
  ctx.fillRect(a.x, a.y, w, t);
  ctx.fillStyle = '#fff';
  ctx.fillRect(a.x, a.y + t * 0.2, w, t * 0.22);
}

function drawCoin(c) {
  const q = project(c.x, c.y, c.z);
  const r = (c.big ? 0.95 : 0.36) * q.s;
  const w = Math.abs(Math.cos(clock * 5 + c.z)) * 0.8 + 0.2;
  ctx.fillStyle = '#ffd21f';
  ctx.strokeStyle = '#fff6b0';
  ctx.lineWidth = Math.max(1, r * 0.25);
  ctx.beginPath();
  ctx.ellipse(q.x, q.y, r * w, r, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.stroke();
}

function drawWing(x, y, size, side, flap) {
  ctx.save();
  ctx.translate(x, y);
  ctx.scale(side * size, size);
  ctx.rotate(flap);
  ctx.fillStyle = '#fff';
  ctx.strokeStyle = '#8fb8ff';
  ctx.lineWidth = 0.04;
  for (let i = 0; i < 4; i++) {          // 羽根を4枚重ねる
    ctx.beginPath();
    ctx.ellipse(0.55 - i * 0.08, -0.25 + i * 0.17, 0.65 - i * 0.1, 0.14, -0.35 + i * 0.1, 0, Math.PI * 2);
    ctx.fill();
    ctx.stroke();
  }
  ctx.restore();
}

function drawItem(it) {
  const q = project(it.x, it.y + Math.sin(clock * 4 + it.z) * 0.15, it.z);
  const r = 0.65 * q.s, info = ITEMS[it.type];
  ctx.fillStyle = it.type === 'wing' ? '#4d7dff' : '#1d2250';
  ctx.strokeStyle = info.color;
  ctx.lineWidth = Math.max(1, r * 0.18);
  ctx.beginPath();
  ctx.arc(q.x, q.y, r, 0, Math.PI * 2);
  ctx.fill();
  ctx.stroke();
  if (it.type === 'wing') {
    drawWing(q.x - r * 0.05, q.y, r * 0.8, 1, 0);
    drawWing(q.x + r * 0.05, q.y, r * 0.8, -1, 0);
  } else {
    ctx.fillStyle = info.color;
    ctx.font = `bold ${r * 1.3}px sans-serif`;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(info.mark, q.x, q.y);
  }
}

function drawCar() {
  const q = project(p.x, p.y, p.z), u = q.s * playerSize();
  ctx.save();
  ctx.translate(q.x, q.y);
  ctx.rotate((p.lane * LANE - p.x) * 0.08);
  ctx.fillStyle = '#15152a';                          // タイヤ
  ctx.fillRect(-u * 1.05, -u * 0.5, u * 0.4, u * 0.6);
  ctx.fillRect(u * 0.65, -u * 0.5, u * 0.4, u * 0.6);
  poly([{ x: -u * 0.6, y: -u * 0.8 }, { x: -u * 0.4, y: -u * 1.35 },
        { x: u * 0.4, y: -u * 1.35 }, { x: u * 0.6, y: -u * 0.8 }], '#bfe4ff');
  ctx.fillStyle = '#ffe45c';                          // 運転する主人公
  ctx.beginPath();
  ctx.arc(0, -u * 0.98, u * 0.22, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = '#ff6b4a';                          // 車体
  ctx.fillRect(-u * 0.95, -u * 0.85, u * 1.9, u * 0.65);
  ctx.fillStyle = '#fff3b0';
  ctx.fillRect(-u * 0.8, -u * 0.68, u * 0.3, u * 0.18);
  ctx.fillRect(u * 0.5, -u * 0.68, u * 0.3, u * 0.18);
  ctx.restore();
}

function drawBoss() {
  const q = project(boss.x, 0, boss.z), u = q.s;
  const oval = (x, y, rx, ry, color, a = 0) => {
    ctx.fillStyle = color;
    ctx.beginPath();
    ctx.ellipse(q.x + x * u, q.y - y * u, rx * u, ry * u, a, 0, Math.PI * 2);
    ctx.fill();
  };
  const two = boss.level === 2;
  const three = boss.level === 3;
  const four = boss.level === 4;
  const skin = boss.hurt > 0 ? '#fff' : four ? '#3a3f55' : three ? '#ff5a4f' : two ? '#b25cff' : '#6fcf4a';
  if (three || four) {                                     // 念力の輪
    ctx.strokeStyle = 'rgba(255,120,240,.8)';
    for (let i = 0; i < 3; i++) {
      const r = 2 + ((clock * 2 + i / 3) % 1) * 1.5;
      ctx.lineWidth = 3;
      ctx.beginPath();
      ctx.ellipse(q.x, q.y - u * 3, r * u, r * u * 0.8, 0, 0, Math.PI * 2);
      ctx.stroke();
    }
  }
  if (two || three || four) {                      // 角
    for (const d of [-1, 1]) {
      poly([{ x: q.x + d * u * 0.6, y: q.y - u * 4.6 }, { x: q.x + d * u * 2, y: q.y - u * 5.6 },
            { x: q.x + d * u * 1.5, y: q.y - u * 4 }], '#ffb03a');
    }
  }
  oval(0, 1.3, 1.1, 1.4, four ? '#c9982a' : three ? '#7a1f1a' : two ? '#4d2673' : '#3d7a35');  // 体
  oval(-1.5, 1.8, 0.35, 1.1, skin, -0.5);           // 腕
  oval(1.5, 1.8, 0.35, 1.1, skin, 0.5);
  oval(0, 3.6, 1.8, 1.5, skin);                     // 頭
  const eye = boss.mode === 'wait' ? (four ? '#7df9ff' : '#111') : '#ff2a2a';
  oval(-0.7, 3.5, 0.55, 0.35, eye, 0.4);
  oval(0.7, 3.5, 0.55, 0.35, eye, -0.4);
  oval(0, 2.7, 0.4, 0.12, '#1d3a18');
  if (three || four) oval(0, 4.4, 0.35, 0.45, '#ffe45c');   // 第3の目
  const w = 4 * u, x = q.x - w / 2, y = q.y - 5.8 * u;   // 体力ゲージ
  ctx.fillStyle = '#000';
  ctx.fillRect(x, y, w, u * 0.4);
  ctx.fillStyle = '#ff3b5c';
  ctx.fillRect(x, y, w * Math.max(0, boss.hp) / BOSSES[boss.level].hp, u * 0.4);
}

function drawBeams() {
  if (!boss || boss.mode === 'wait') return;
  const fire = boss.mode === 'fire';
  if (boss.melt) {                     // 道全体が溶ける
    const blink = Math.floor(clock * 8) % 2;
    quad(-HALF, HALF, p.z - 3, p.z + 45, fire ? '#ff5a00' : `rgba(255,140,0,${blink ? 0.6 : 0.3})`);
    for (let i = 0; i < 24; i++) {     // 泡立つ溶岩
      const z = p.z + (i * 7.3) % 40, x = ((i * 2.9) % 7) - 3.5;
      const q = project(x, 0.05, z), r = q.s * (fire ? 0.45 : 0.18) * (0.5 + Math.abs(Math.sin(clock * 9 + i)));
      ctx.fillStyle = i % 2 ? '#ffe45c' : '#ffb000';
      ctx.beginPath();
      ctx.ellipse(q.x, q.y, r, r * 0.5, 0, 0, Math.PI * 2);
      ctx.fill();
    }
  }
  for (const l of boss.lanes) {
    const x = l * LANE;
    const on = fire || Math.floor(clock * 8) % 2;
    if (!boss.melt) quad(x - 1, x + 1, p.z - 3, boss.z, fire ? 'rgba(255,255,120,.85)' : `rgba(255,30,30,${on ? 0.55 : 0.25})`);
    if (fire) {
      ctx.strokeStyle = '#ff4df0';
      ctx.lineWidth = 8 + Math.sin(clock * 60) * 3;
      const from = project(boss.x + l * 0.4, 3.5, boss.z), to = project(x, 0, p.z - 1);
      ctx.beginPath();
      ctx.moveTo(from.x, from.y);
      ctx.lineTo(to.x, to.y);
      ctx.stroke();
    }
  }
}

// ギザギザの稲妻を1本描く
function bolt(a, b, spread) {
  const points = [a];
  for (let i = 1; i < 9; i++) {
    const t = i / 9;
    points.push({ x: a.x + (b.x - a.x) * t + rand(-spread, spread), y: a.y + (b.y - a.y) * t + rand(-spread, spread) });
  }
  points.push(b);
  for (const [width, color] of [[9, 'rgba(90,160,255,.35)'], [4, '#7df9ff'], [1.5, '#fff']]) {
    ctx.lineWidth = width;
    ctx.strokeStyle = color;
    ctx.beginPath();
    points.forEach((q, i) => i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y));
    ctx.stroke();
  }
}

// 念力: 地底人とプレイヤーを電撃の光で包む
function drawPsychic() {
  if (p.float <= 0 || !boss) return;
  const me = project(p.x, p.y + 0.8, p.z), foe = project(boss.x, 3, boss.z);
  for (const [q, size] of [[me, 1.5], [foe, 2.8]]) {
    const r = size * q.s;
    const glow = ctx.createRadialGradient(q.x, q.y, 0, q.x, q.y, r);
    glow.addColorStop(0, 'rgba(255,255,255,.55)');
    glow.addColorStop(0.55, 'rgba(90,200,255,.4)');
    glow.addColorStop(1, 'rgba(90,120,255,0)');
    ctx.fillStyle = glow;
    ctx.beginPath();
    ctx.arc(q.x, q.y, r, 0, Math.PI * 2);
    ctx.fill();
    for (let i = 0; i < 5; i++) {             // まわりを走る放電
      const a = rand(0, Math.PI * 2), b = a + rand(1, 2.5);
      bolt({ x: q.x + Math.cos(a) * r * 0.7, y: q.y + Math.sin(a) * r * 0.7 },
           { x: q.x + Math.cos(b) * r * 0.7, y: q.y + Math.sin(b) * r * 0.7 }, r * 0.12);
    }
  }
  for (let i = 0; i < 3; i++) bolt(foe, me, 18);   // 2人を結ぶ稲妻
}

function drawRocks() {
  for (const r of rocks) {
    const x = r.lane * LANE;
    quad(x - 1, x + 1, p.z - 1.5, p.z + 2, `rgba(255,160,0,${Math.floor(clock * 10) % 2 ? 0.75 : 0.4})`);
    for (let i = 0; i < 6; i++) {               // 落ちてくる土の塊
      const q = project(x + ((i * 7) % 5 - 2) * 0.35, Math.max(0.3, r.t * 11 + i * 0.5), p.z + 0.3 + (i % 3) * 0.5);
      ctx.fillStyle = i % 2 ? '#8a5a36' : '#5c3a20';
      ctx.beginPath();
      ctx.arc(q.x, q.y, q.s * (0.3 + (i % 3) * 0.1), 0, Math.PI * 2);
      ctx.fill();
    }
  }
}

function drawPlayer() {
  if (platformAt(p.z) && !p.falling) {
    const sh = project(p.x, 0, p.z);
    ctx.fillStyle = 'rgba(0,0,40,.3)';
    ctx.beginPath();
    const size = Math.max(0.3, 0.75 - p.y * 0.1);
    ctx.ellipse(sh.x, sh.y, size * sh.s, size * sh.s * 0.3, 0, 0, Math.PI * 2);
    ctx.fill();
  }
  if (power.car > 0) return drawCar();
  const q = project(p.x, p.y, p.z), u = q.s * playerSize();
  const run = p.grounded ? Math.sin(clock * speed * 1.1) : 0.6;
  ctx.save();
  ctx.translate(q.x, q.y - u * 0.8);
  ctx.rotate(p.spin + (p.lane * LANE - p.x) * 0.12);
  if (power.wing > 0) {
    const flap = Math.sin(clock * 18) * 0.4;
    drawWing(-u * 0.25, -u * 0.15, u * 1.3, -1, flap);
    drawWing(u * 0.25, -u * 0.15, u * 1.3, 1, flap);
  }
  if (power.star > 0 || power.safe > 0) {   // 無敵の光
    ctx.fillStyle = `hsla(${(clock * 400) % 360},100%,65%,.45)`;
    ctx.beginPath();
    ctx.arc(0, -u * 0.15, u * 1.05, 0, Math.PI * 2);
    ctx.fill();
  }
  ctx.lineCap = 'round';
  ctx.strokeStyle = '#1d2250';
  ctx.lineWidth = u * 0.22;
  ctx.beginPath();
  ctx.moveTo(-u * 0.2, u * 0.3); ctx.lineTo(-u * 0.28, u * (0.72 - Math.max(0, run) * 0.3));
  ctx.moveTo(u * 0.2, u * 0.3); ctx.lineTo(u * 0.28, u * (0.72 - Math.max(0, -run) * 0.3));
  ctx.moveTo(-u * 0.3, -u * 0.2); ctx.lineTo(-u * 0.65, u * (p.grounded ? run * 0.25 : -0.6));
  ctx.moveTo(u * 0.3, -u * 0.2); ctx.lineTo(u * 0.65, u * (p.grounded ? -run * 0.25 : -0.6));
  ctx.stroke();
  ctx.fillStyle = '#ff4f7b';
  ctx.beginPath();
  ctx.ellipse(0, 0, u * 0.38, u * 0.45, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = '#ffe45c';
  ctx.beginPath();
  ctx.arc(0, -u * 0.64, u * 0.3, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
}

function draw() {
  camX = p.x * 0.6;
  camY = Math.max(3.6 + Math.max(-1, p.y) * 0.6, p.y + (power.wing > 0 || p.glide ? 3 : 1.6));
  camZ = p.z - 6;

  ctx.save();
  if (shake > 0) ctx.translate(rand(-1, 1) * shake * 30, rand(-1, 1) * shake * 30);
  drawSky();

  if (p.falling) drawPlayer();
  for (let i = platforms.length - 1; i >= 0; i--) drawPlatform(platforms[i]);

  // 無敵中に穴の上を走るときの光の橋
  if (state === 'play' && power.safe > 0 && power.wing <= 0 && !platformAt(p.z)) {
    for (let i = 0; i < 8; i++) {
      quad(p.x - 1, p.x + 1, p.z - 2 + i, p.z - 1.2 + i, `hsla(${(i * 45 + clock * 300) % 360},100%,65%,.7)`);
    }
  }

  if (boss) { drawBoss(); drawBeams(); }

  // 物体は奥から順に描く
  const list = [];
  for (const h of hurdles) list.push({ z: h.z, draw: () => drawHurdle(h) });
  for (const c of coins) list.push({ z: c.z, draw: () => drawCoin(c) });
  for (const it of items) list.push({ z: it.z, draw: () => drawItem(it) });
  if (!p.falling) list.push({ z: p.z, draw: drawPlayer });
  list.filter(o => o.z > camZ + 1.5 && o.z < camZ + FAR)
      .sort((a, b) => b.z - a.z)
      .forEach(o => o.draw());

  for (const q of particles) {
    const a = project(q.x, q.y, q.z);
    if (a.d < 1) continue;
    ctx.fillStyle = q.color;
    ctx.globalAlpha = Math.min(1, q.life * 2);
    ctx.fillRect(a.x, a.y, a.s * 0.14, a.s * 0.14);
  }
  ctx.globalAlpha = 1;
  drawRocks();
  drawPsychic();
  for (const b of bullets) {
    const a = project(b.x, b.y, b.z);
    ctx.fillStyle = '#7df9ff';
    ctx.beginPath();
    ctx.arc(a.x, a.y, Math.max(3, a.s * 0.3), 0, Math.PI * 2);
    ctx.fill();
  }

  // スピード線
  if (state === 'play') {
    const rush = (speed - START_SPEED) / (MAX_SPEED - START_SPEED) + (p.vy > 12 ? 0.7 : 0)
      + (power.wing > 0 ? 1.5 : power.dash > 0 ? 0.8 : 0);
    ctx.strokeStyle = `rgba(255,255,255,${Math.min(0.6, 0.12 + rush * 0.4)})`;
    ctx.lineWidth = 2;
    ctx.beginPath();
    for (let i = 0; i < 18; i++) {
      const a = rand(0, Math.PI * 2), r = Math.max(W, H) * rand(0.45, 0.65);
      const len = 20 + rush * 90;
      ctx.moveTo(W / 2 + Math.cos(a) * r, horizon + Math.sin(a) * r);
      ctx.lineTo(W / 2 + Math.cos(a) * (r + len), horizon + Math.sin(a) * (r + len));
    }
    ctx.stroke();
  }
  // 無敵・最高加速の流れ線
  if (state === 'play' && (power.star > 0 || dashCount >= 3)) {
    ctx.lineWidth = 5;
    for (let i = 0; i < 28; i++) {
      const a = i * 2.4, t = (clock * 2.5 + i * 0.137) % 1;
      const r0 = Math.max(W, H) * (0.12 + t * 0.7), r1 = r0 + 40 + t * 180;
      ctx.strokeStyle = `hsla(${(i * 40 + clock * 200) % 360},100%,75%,${Math.min(1, t * 1.6)})`;
      ctx.beginPath();
      ctx.moveTo(W / 2 + Math.cos(a) * r0, horizon + Math.sin(a) * r0);
      ctx.lineTo(W / 2 + Math.cos(a) * r1, horizon + Math.sin(a) * r1);
      ctx.stroke();
    }
  }
  ctx.restore();

  if (flash.time > 0 && state === 'play') {
    ctx.font = `900 ${Math.min(32, W / 16)}px sans-serif`;
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.lineWidth = 5;
    ctx.strokeStyle = '#2a1650';
    ctx.strokeText(flash.text, W / 2, H * 0.23);
    ctx.fillStyle = '#ffe45c';
    ctx.fillText(flash.text, W / 2, H * 0.23);
  }

  if (trans) {
    const a = trans.t < 0.6 ? trans.t / 0.5 : (1.3 - trans.t) / 0.5;
    ctx.fillStyle = `rgba(0,0,0,${Math.max(0, Math.min(1, a))})`;
    ctx.fillRect(0, 0, W, H);
    if (trans.name !== 'sky') {
      const info = ZONES[trans.name];
      ctx.fillStyle = '#ffe45c';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.font = `900 ${Math.min(48, W / 11)}px sans-serif`;
      ctx.fillText(info.name, W / 2, H / 2 - 24);
      ctx.fillText(`+${info.points}`, W / 2, H / 2 + 36);
    }
  }
}

// ---------- デバッグモード(タイトル画面で t y u の順に押す) ----------
let typed = [];
const debugScreen = $('debug');
window.addEventListener('keydown', e => {
  if (state !== 'title' || e.repeat) return;
  typed = [...typed, e.code].slice(-3);      // 日本語入力中でも反応するようキーの位置で判定
  if (typed.join() === 'KeyT,KeyY,KeyU') debugScreen.classList.add('show');
});

function closeDebug() {
  debugScreen.classList.remove('show');
  typed = [];
}

function startFromBoss(level) {
  closeDebug();
  start();
  debugRun = true;
  speed = 24;
  bossLevel = level;         // 1つ前の地底人を倒した後
  homing = HOMING_TIME;      // ホーミー弾を所持
  switchZone('under');       // もう一度地底へ
}
for (const level of [2, 3, 4]) {
  $(`debug-boss${level}`).addEventListener('click', e => { e.target.blur(); startFromBoss(level); });
}
$('debug-close').addEventListener('click', closeDebug);

// ---------- ループ ----------
let last = 0;
function loop(t) {
  const dt = Math.min(0.033, (t - last) / 1000 || 0);
  last = t;
  clock += dt;
  update(dt);
  draw();
  requestAnimationFrame(loop);
}
reset();
requestAnimationFrame(loop);
