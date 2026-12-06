// main.ts -- Rubik's Cube solver for rubiks-cube-solver-01-run-20261206.
//
// Strategy: a two-phase (Kociemba) search with pruning tables. Phase 1
// enumerates subgroup states at each depth once, and phase 2 finishes the
// best of them with iterative deepening, so the search keeps improving the
// solution while its (deterministic) node budget lasts. Written from
// scratch for this competition; only the puzzle definition (faces, the six
// quarter turns, the facelet layout) comes from the kit's subject
// definition. Node 22, no dependencies, no network.
//
// Determinism: the program reads no clock and no randomness. Every search is
// bounded by a node count, never by elapsed time, so two executions of the
// same set write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const DEBUG = process.env.MAKEFUN_DEBUG === '1';
const log = (...a) => { if (DEBUG) console.error(...a); };

// ---------------------------------------------------------------- puzzle definition
// Faces U R F D L B; corners URF UFL ULB UBR DFR DLF DBL DRB; edges
// UR UF UL UB DR DF DL DB FR FL BL BR. A move number is face*3 + power
// (0 = clockwise quarter, 1 = half, 2 = counter-clockwise quarter).
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7, FR = 8, FL = 9, BL = 10, BR = 11;
const FACES = 'URFDLB';

// The six clockwise quarter turns as cubie permutations / orientation deltas.
const BASIC = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Facelet indices (Kociemba order: faces U R F D L B, nine facelets each).
const fl = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Compose two moves: the result of applying a first, then b.
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = b.cp[to]; cp[to] = a.cp[from]; co[to] = (a.co[from] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = b.ep[to]; ep[to] = a.ep[from]; eo[to] = (a.eo[from] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}

// The 18 moves as cubie tables: MCP/MCO/MEP/MEO[m][to].
const MCP = [], MCO = [], MEP = [], MEO = [];
for (let face = 0; face < 6; face++) {
  const q = BASIC[face];
  const h = composeMove(q, q);
  const c = composeMove(h, q);
  MCP[face * 3] = q.cp; MCO[face * 3] = q.co; MEP[face * 3] = q.ep; MEO[face * 3] = q.eo;
  MCP[face * 3 + 1] = h.cp; MCO[face * 3 + 1] = h.co; MEP[face * 3 + 1] = h.ep; MEO[face * 3 + 1] = h.eo;
  MCP[face * 3 + 2] = c.cp; MCO[face * 3 + 2] = c.co; MEP[face * 3 + 2] = c.ep; MEO[face * 3 + 2] = c.eo;
}
const INV = new Array(18);
for (let m = 0; m < 18; m++) { const face = (m / 3) | 0, pow = m % 3; INV[m] = face * 3 + (pow === 0 ? 2 : pow === 2 ? 0 : 1); }
const MOVE_NAME = [];
for (let face = 0; face < 6; face++) for (let pow = 0; pow < 3; pow++) MOVE_NAME.push(FACES[face] + ['', '2', "'"][pow]);
// Phase-2 moves (quarter turns of U/D, half turns of R/L/F/B) and their faces.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_FACE = P2_MOVES.map((m) => (m / 3) | 0);

// A cube in cubie form.
function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}
// Apply move m to a cubie cube in place.
function applyCubie(c, m) {
  const cp = c.cp, co = c.co, ep = c.ep, eo = c.eo;
  const mp = MCP[m], mc = MCO[m], me = MEP[m], mo = MEO[m];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = mp[to]; ncp[to] = cp[from]; nco[to] = (co[from] + mc[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = me[to]; nep[to] = ep[from]; neo[to] = (eo[from] + mo[to]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  return c;
}
function isSolvedCubie(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------- coordinates
// twist: corner orientation, 0..2186 (base 3 over co[0..6]; co[7] is forced).
// flip:  edge orientation, 0..2047 (base 2 over eo[0..10]; eo[11] is forced).
// slice: positions of the four middle-slice edges (FR FL BL BR) among the
//        twelve edge slots, 0..494 (combinatorial rank).
// cp:    corner permutation, 0..40319 (factorial number system).
// epUD:  permutation of the eight U/D edges, 0..40319.
// slicePerm: permutation of the four middle-slice edges, 0..23.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK[n] = [];
  for (let k = 0; k <= 4; k++) CNK[n][k] = k === 0 ? 1 : n < k ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
function encodeTwist(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function decodeTwist(t, co) {
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
function encodeFlip(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; }
function decodeFlip(f, eo) {
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
}
// Positions of the slice edges (8..11) in ep, sorted ascending, -> rank.
// Ranked so the solved state (slice edges at slots 8,9,10,11) is 0: the
// rank is C(11-p3,1) + C(11-p2,2) + C(11-p1,3) + C(11-p0,4).
function encodeSlice(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return CNK[11 - pos[3]][1] + CNK[11 - pos[2]][2] + CNK[11 - pos[1]][3] + CNK[11 - pos[0]][4];
}
function decodeSlice(s, ep) {
  // Fill ep with the slice edges at the ranked positions, other edges in
  // order elsewhere (their identities do not affect where slice edges go).
  let r = s;
  const pos = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) {
    let n = k - 1;
    while (n < 11 && CNK[n + 1][k] <= r) n++;
    pos[4 - k] = 11 - n;
    r -= CNK[n][k];
  }
  let nxt = 0;
  for (let i = 0; i < 12; i++) ep[i] = -1;
  for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + k;
  for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = nxt++;
}
function encodePerm(p) {
  const n = p.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}
function decodePerm(idx, n, p) {
  const rem = [];
  for (let i = 0; i < n; i++) rem.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx %= f;
    p[i] = rem.splice(d, 1)[0];
  }
}
function encodeEpUD(ep) { return encodePerm(ep.slice(0, 8)); }
function encodeSlicePerm(ep) { return encodePerm([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]); }

// Coordinate move tables, built by decoding, applying a move, re-encoding.
const twistMove = new Int16Array(2187 * 18);
const flipMove = new Int16Array(2048 * 18);
const sliceMove = new Int16Array(495 * 18);
const cpMove = new Int32Array(40320 * 18);
const cpMove2 = new Int32Array(40320 * 10);
const epUDMove2 = new Int32Array(40320 * 10);
const slicePermMove2 = new Int16Array(24 * 10);
function buildCoordTables() {
  const co = new Array(8), eo = new Array(12), ep = new Array(12), cp = new Array(8);
  for (let t = 0; t < 2187; t++) {
    decodeTwist(t, co);
    for (let m = 0; m < 18; m++) {
      const nco = new Array(8);
      for (let to = 0; to < 8; to++) nco[to] = (co[MCP[m][to]] + MCO[m][to]) % 3;
      twistMove[t * 18 + m] = encodeTwist(nco);
    }
  }
  for (let f = 0; f < 2048; f++) {
    decodeFlip(f, eo);
    for (let m = 0; m < 18; m++) {
      const neo = new Array(12);
      for (let to = 0; to < 12; to++) neo[to] = eo[MEP[m][to]] ^ MEO[m][to];
      flipMove[f * 18 + m] = encodeFlip(neo);
    }
  }
  for (let s = 0; s < 495; s++) {
    decodeSlice(s, ep);
    for (let m = 0; m < 18; m++) {
      const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[MEP[m][to]];
      sliceMove[s * 18 + m] = encodeSlice(nep);
    }
  }
  for (let c = 0; c < 40320; c++) {
    decodePerm(c, 8, cp);
    for (let m = 0; m < 18; m++) {
      const ncp = new Array(8);
      for (let to = 0; to < 8; to++) ncp[to] = cp[MCP[m][to]];
      cpMove[c * 18 + m] = encodePerm(ncp);
    }
    for (let p = 0; p < 10; p++) {
      const m = P2_MOVES[p];
      const ncp = new Array(8);
      for (let to = 0; to < 8; to++) ncp[to] = cp[MCP[m][to]];
      cpMove2[c * 10 + p] = encodePerm(ncp);
    }
  }
  // Phase-2 edge tables: U/D edges permute among slots 0..7, slice edges
  // among slots 8..11, so both coordinates stay valid under P2 moves.
  for (let e = 0; e < 40320; e++) {
    decodePerm(e, 8, cp); // reuse cp as scratch for the 8 U/D edges
    for (let p = 0; p < 10; p++) {
      const m = P2_MOVES[p];
      const nep = new Array(8);
      for (let to = 0; to < 8; to++) nep[to] = cp[MEP[m][to]];
      epUDMove2[e * 10 + p] = encodePerm(nep);
    }
  }
  for (let s = 0; s < 24; s++) {
    decodePerm(s, 4, cp); // scratch: the 4 slice edges, values 0..3
    for (let p = 0; p < 10; p++) {
      const m = P2_MOVES[p];
      const nsp = new Array(4);
      for (let to = 0; to < 4; to++) nsp[to] = cp[MEP[m][8 + to] - 8];
      slicePermMove2[s * 10 + p] = encodePerm(nsp);
    }
  }
}

// ---------------------------------------------------------------- pruning tables
// Breadth-first distances over a pair of coordinates: the exact number of
// moves needed to bring that pair to (0,0) from the solved state, ignoring
// everything else. Each is an admissible heuristic for its phase.
function bfsPair(aSize, bSize, aMove, bMove, stride, moves) {
  const total = aSize * bSize;
  const prun = new Int8Array(total).fill(-1);
  const q = new Int32Array(total);
  let head = 0, tail = 0;
  prun[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const cur = q[head++];
    const a = (cur / bSize) | 0, b = cur % bSize;
    const d = prun[cur] + 1;
    const aBase = a * stride, bBase = b * stride;
    for (let i = 0; i < moves.length; i++) {
      const mv = moves[i];
      const na = aMove[aBase + mv], nb = bMove[bBase + mv];
      const nidx = na * bSize + nb;
      if (prun[nidx] < 0) { prun[nidx] = d; q[tail++] = nidx; }
    }
  }
  return prun;
}
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const ALL10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
let sliceTwistPrun, sliceFlipPrun, cpSlicePrun, epUDSlicePrun;
function buildPruningTables() {
  sliceTwistPrun = bfsPair(495, 2187, sliceMove, twistMove, 18, ALL18);
  sliceFlipPrun = bfsPair(495, 2048, sliceMove, flipMove, 18, ALL18);
  cpSlicePrun = bfsPair(40320, 24, cpMove2, slicePermMove2, 10, ALL10);
  epUDSlicePrun = bfsPair(40320, 24, epUDMove2, slicePermMove2, 10, ALL10);
}
// Phase-1 heuristic: moves still needed to reach the phase-2 subgroup.
function hPhase1(twist, flip, slice) {
  const a = sliceTwistPrun[slice * 2187 + twist];
  const b = sliceFlipPrun[slice * 2048 + flip];
  return a > b ? a : b;
}
// Phase-2 heuristic: moves still needed to solve from inside the subgroup.
function hPhase2(cp, epUD, sp) {
  const a = cpSlicePrun[cp * 24 + sp];
  const b = epUDSlicePrun[epUD * 24 + sp];
  return a > b ? a : b;
}

// ---------------------------------------------------------------- search
// Node budget (a deterministic work limit, never the clock).
const TWOPHASE_BUDGET = 40000000;
const GREEDY_BUDGET = 500000;
let nodesUsed = 0, nodeBudget = 0, aborted = false;
let foundPath = null;
let p1Nodes = 0, p2Nodes = 0;

// Search state: coordinates maintained incrementally. The edge array is
// NOT kept here: it is only needed at a subgroup state, where it is rebuilt
// by replaying the path from the initial cube (a few leaves, not every
// node), which makes the depth-first step four table lookups.
function stateFromCube(c) {
  return { twist: encodeTwist(c.co), flip: encodeFlip(c.eo), slice: encodeSlice(c.ep), cp: encodePerm(c.cp) };
}
function cloneState(st) {
  return { twist: st.twist, flip: st.flip, slice: st.slice, cp: st.cp };
}
function applyState(st, m) {
  st.twist = twistMove[st.twist * 18 + m];
  st.flip = flipMove[st.flip * 18 + m];
  st.slice = sliceMove[st.slice * 18 + m];
  st.cp = cpMove[st.cp * 18 + m];
}
// The edge array after applying `path` to `initEp` (a copy is returned).
function epAtPath(initEp, path) {
  const ep = initEp.slice();
  const tmp = new Array(12);
  for (const m of path) {
    const mp = MEP[m];
    for (let i = 0; i < 12; i++) tmp[i] = ep[i];
    for (let to = 0; to < 12; to++) ep[to] = tmp[mp[to]];
  }
  return ep;
}
// Move-order pruning: no two moves on the same face in a row, and within a
// run on one axis the "first" face (U/R/F) always precedes the "second"
// (D/L/B); the two orders reach the same state, so one of them suffices.
function moveAllowed(m, lastFace) {
  if (lastFace < 0) return true;
  const face = (m / 3) | 0;
  if (face === lastFace) return false;
  if (face === ((lastFace + 3) % 6) && lastFace >= 3) return false;
  return true;
}

// Phase 2: depth-first search inside the subgroup, coordinates only.
function dfsPhase2(cp, epUD, sp, depth, maxD2, lastFace, path) {
  if (aborted) return false;
  nodesUsed++; p2Nodes++;
  if (nodesUsed > nodeBudget) { aborted = true; return false; }
  if (cp === 0 && epUD === 0 && sp === 0) { foundPath = path.slice(); return true; }
  if (depth === maxD2) return false;
  if (depth + hPhase2(cp, epUD, sp) > maxD2) return false;
  for (let p = 0; p < 10; p++) {
    const face = P2_FACE[p];
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === ((lastFace + 3) % 6) && lastFace >= 3) continue;
    path.push(P2_MOVES[p]);
    if (dfsPhase2(cpMove2[cp * 10 + p], epUDMove2[epUD * 10 + p], slicePermMove2[sp * 10 + p], depth + 1, maxD2, face, path)) return true;
    path.pop();
    if (aborted) return false;
  }
  return false;
}

// Best solution found so far in the current cube's two-phase search.
let bestSol = null, bestLen = Infinity;
// The initial edge array of the cube being solved (for rebuilding the edge
// array at a subgroup state by replaying the path).
let curInitEp = null;

// Phase 2 with iterative deepening: the shortest phase-2 solution for a
// subgroup state, up to maxD2 moves, or null. `prefix` is the phase-1 path.
function phase2Solve(cp, epUD, sp, maxD2, prefix) {
  const h2 = hPhase2(cp, epUD, sp);
  if (h2 > maxD2) return null;
  for (let d2 = h2; d2 <= maxD2; d2++) {
    foundPath = null;
    if (dfsPhase2(cp, epUD, sp, 0, d2, -1, prefix.slice())) return foundPath;
    if (aborted) return null;
  }
  return null;
}

// Called for a subgroup state reached by `path`: finish it in phase 2 when
// it can still beat the best solution found so far, and keep the best.
// One bounded depth-first search (no iterative deepening here: the bound is
// already tight, and re-running the failed depths for every subgroup state
// would cost more than the shorter finish is worth).
function tryG1(cp, path) {
  const maxD2 = bestLen - 1 - path.length;
  if (maxD2 < 0) return;
  const ep = epAtPath(curInitEp, path);
  const epUD = encodeEpUD(ep), sp = encodeSlicePerm(ep);
  if (hPhase2(cp, epUD, sp) > maxD2) return;
  foundPath = null;
  if (dfsPhase2(cp, epUD, sp, 0, maxD2, -1, path.slice())) {
    bestSol = foundPath; bestLen = foundPath.length;
    log('  new best', bestLen, 'via d1', path.length);
  }
}

// Phase 1: enumerate every sequence of exactly maxD1 moves that reaches
// the subgroup, calling tryG1 for each. Each depth is enumerated once.
// Coordinates travel as arguments (no mutate-and-undo), so a step is four
// table lookups.
function dfsPhase1Enum(twist, flip, slice, cp, depth, maxD1, lastFace, path) {
  if (aborted) return;
  nodesUsed++; p1Nodes++;
  if (nodesUsed > nodeBudget) { aborted = true; return; }
  if (depth === maxD1) {
    if (twist === 0 && flip === 0 && slice === 0) tryG1(cp, path);
    return;
  }
  if (depth + hPhase1(twist, flip, slice) > maxD1) return;
  for (let m = 0; m < 18; m++) {
    if (!moveAllowed(m, lastFace)) continue;
    path.push(m);
    dfsPhase1Enum(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], cpMove[cp * 18 + m], depth + 1, maxD1, (m / 3) | 0, path);
    path.pop();
    if (aborted) return;
  }
}

// Two-phase search: for each phase-1 depth in turn, enumerate its subgroup
// states and finish the best of them in phase 2. A depth is only searched
// while it can still beat the best solution found so far. `initialBest` is
// a length every real solution must beat (from the greedy run, or a safe
// cap when there is none).
function solveTwoPhase(init, initialBest) {
  bestSol = null; bestLen = initialBest;
  const h1 = hPhase1(init.twist, init.flip, init.slice);
  log('solveTwoPhase h1=', h1, 'initialBest', initialBest);
  for (let d1 = 0; d1 <= 12; d1++) {
    if (bestLen - 1 - d1 < 0) break;
    const before = nodesUsed;
    dfsPhase1Enum(init.twist, init.flip, init.slice, init.cp, 0, d1, -1, []);
    log('  d1', d1, 'nodes', nodesUsed - before, 'best', bestLen === Infinity ? '-' : bestLen);
    if (aborted) break;
  }
  return bestSol;
}

// Greedy fallback: first subgroup state found (any depth up to 12), then
// the shortest phase-2 finish for it. Always produces a solution.
function dfsGreedy(twist, flip, slice, cp, depth, lastFace, path) {
  if (aborted) return false;
  nodesUsed++;
  if (nodesUsed > nodeBudget) { aborted = true; return false; }
  if (twist === 0 && flip === 0 && slice === 0) {
    const ep = epAtPath(curInitEp, path);
    const sol = phase2Solve(cp, encodeEpUD(ep), encodeSlicePerm(ep), 18, path);
    if (sol) { foundPath = sol; return true; }
    if (aborted) return false;
  }
  if (depth === 12) return false;
  if (depth + hPhase1(twist, flip, slice) > 12) return false;
  for (let m = 0; m < 18; m++) {
    if (!moveAllowed(m, lastFace)) continue;
    path.push(m);
    if (dfsGreedy(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], cpMove[cp * 18 + m], depth + 1, (m / 3) | 0, path)) return true;
    path.pop();
    if (aborted) return false;
  }
  return false;
}
function solveGreedy(init) {
  foundPath = null;
  if (dfsGreedy(init.twist, init.flip, init.slice, init.cp, 0, -1, [])) return foundPath;
  return null;
}

// Solve one cube: a greedy solution first (a tight initial best), then the
// two-phase search to improve it. Verifies the result by replaying the
// moves on the cube; returns null only if nothing verifies.
function solveCube(cube) {
  const init = stateFromCube(cube);
  curInitEp = cube.ep.slice();
  nodesUsed = 0; aborted = false; nodeBudget = GREEDY_BUDGET;
  const greedy = solveGreedy(init);
  const initialBest = greedy ? greedy.length : 25;
  nodesUsed = 0; aborted = false; nodeBudget = TWOPHASE_BUDGET;
  let sol = solveTwoPhase(init, initialBest);
  if (!sol) sol = greedy;
  if (!sol) return null;
  log('solved:', sol.length, 'moves, nodes', nodesUsed, 'greedy was', greedy ? greedy.length : '-');
  const check = solvedCube();
  check.cp = cube.cp.slice(); check.co = cube.co.slice(); check.ep = cube.ep.slice(); check.eo = cube.eo.slice();
  for (const m of sol) applyCubie(check, m);
  if (!isSolvedCubie(check)) {
    log('VERIFICATION FAILED for a', sol.length, '-move solution');
    return null;
  }
  return sol;
}

// ---------------------------------------------------------------- driver
export { stateFromCube, cloneState, applyState, epAtPath, solveCube, solveTwoPhase, solveGreedy, buildCoordTables, buildPruningTables, hPhase1, hPhase2, encodeTwist, encodeFlip, encodeSlice, encodePerm, encodeEpUD, encodeSlicePerm, decodeSlice, decodePerm, decodeTwist, decodeFlip, cubeFromFacelets, applyCubie, isSolvedCubie, solvedCube, MOVE_NAME, P2_MOVES, INV };
export const TABLES = { get twistMove() { return twistMove; }, get flipMove() { return flipMove; }, get sliceMove() { return sliceMove; }, get cpMove() { return cpMove; }, get cpMove2() { return cpMove2; }, get epUDMove2() { return epUDMove2; }, get slicePermMove2() { return slicePermMove2; }, get sliceTwistPrun() { return sliceTwistPrun; }, get sliceFlipPrun() { return sliceFlipPrun; }, get cpSlicePrun() { return cpSlicePrun; }, get epUDSlicePrun() { return epUDSlicePrun; } };

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildCoordTables();
buildPruningTables();
log('tables built');

for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = cubeFromFacelets(text);
  let sol = null;
  if (cube) sol = solveCube(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol ? sol.map((m) => MOVE_NAME[m]).join(' ') + '\n' : '\n');
  log(id, sol ? sol.length + ' moves' : 'FAILED');
}
