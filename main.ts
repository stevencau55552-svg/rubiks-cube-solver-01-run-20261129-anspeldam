// Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01-run-20261129 (@anspeldam).
//
// Original implementation of Herbert Kociemba's two-phase algorithm:
//   phase 1 reaches the subgroup <U, D, R2, F2, L2, B2> (twist 0, flip 0, slice edges in the slice),
//   phase 2 solves inside that subgroup.
// Search keeps improving on the first solution under a fixed node budget (work-counted,
// never wall-clock, so two runs write identical bytes) and tries six views of each cube
// (three axis rotations, each also inverted), keeping the shortest verified solution.
// Node 22 built-in modules only; tables are generated at startup from the move definitions.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ cube model
// Faces U R F D L B (0..5). Corners: URF UFL ULB UBR DFR DLF DBL DRB (0..7).
// Edges: UR UF UL UB DR DF DL DB FR FL BL BR (0..11). Facelets: Kociemba order, 9 per face.
const FACE_LETTERS = 'URFDLB';
const CORNER_FACELETS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELETS = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_NAMES = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_NAMES = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Quarter turns U R F D L B as cubie permutations: newCp[to] = oldCp[cp[to]], orientations add.
const QUARTER = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function solvedState() {
  return {
    cp: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7]),
    co: new Int8Array(8),
    ep: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
    eo: new Int8Array(12),
  };
}
function copyState(s) {
  return { cp: Int8Array.from(s.cp), co: Int8Array.from(s.co), ep: Int8Array.from(s.ep), eo: Int8Array.from(s.eo) };
}
// out = a followed by b (apply a's cubies through b's permutation).
function composeInto(out, a, b) {
  for (let to = 0; to < 8; to++) {
    const from = b.cp[to];
    out.cp[to] = a.cp[from];
    out.co[to] = (a.co[from] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = b.ep[to];
    out.ep[to] = a.ep[from];
    out.eo[to] = (a.eo[from] + b.eo[to]) % 2;
  }
  return out;
}
function compose(a, b) {
  return composeInto(solvedState(), a, b);
}
// All 18 moves: index = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES18 = [];
for (let face = 0; face < 6; face++) {
  const q = {
    cp: Int8Array.from(QUARTER[face].cp), co: Int8Array.from(QUARTER[face].co),
    ep: Int8Array.from(QUARTER[face].ep), eo: Int8Array.from(QUARTER[face].eo),
  };
  const h = compose(q, q);
  const c = compose(h, q);
  MOVES18.push(q, h, c);
}
const MOVE_SUFFIX = ['', '2', "'"];
const moveText = (m) => FACE_LETTERS[(m / 3) | 0] + MOVE_SUFFIX[m % 3];

function applyMoves(state, moves) {
  const tmp = solvedState();
  for (const m of moves) {
    composeInto(tmp, state, MOVES18[m]);
    state.cp.set(tmp.cp); state.co.set(tmp.co); state.ep.set(tmp.ep); state.eo.set(tmp.eo);
  }
  return state;
}
function isSolvedState(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}
function toFacelets(s) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACE_LETTERS[f];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELETS[i][(n + s.co[i]) % 3]] = CORNER_NAMES[s.cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELETS[i][(n + s.eo[i]) % 2]] = EDGE_NAMES[s.ep[i]][n];
  }
  return out.join('');
}
function fromFacelets(text) {
  if (typeof text !== 'string' || !/^[URFDLB]{54}$/.test(text)) return null;
  for (let f = 0; f < 6; f++) if (text[9 * f + 4] !== FACE_LETTERS[f]) return null;
  const s = solvedState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && text[CORNER_FACELETS[i][ori]] !== 'U' && text[CORNER_FACELETS[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = text[CORNER_FACELETS[i][ori]];
    const b = text[CORNER_FACELETS[i][(ori + 1) % 3]];
    const c = text[CORNER_FACELETS[i][(ori + 2) % 3]];
    const j = CORNER_NAMES.findIndex((name) => name[0] === a && name[1] === b && name[2] === c);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    s.cp[i] = j;
    s.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = text[EDGE_FACELETS[i][0]];
    const b = text[EDGE_FACELETS[i][1]];
    let j = EDGE_NAMES.findIndex((name) => name[0] === a && name[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_NAMES.findIndex((name) => name[0] === b && name[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    s.ep[i] = j;
    s.eo[i] = o;
  }
  if (toFacelets(s) !== text) return null;
  return s;
}
function invertState(s) {
  const inv = solvedState();
  for (let i = 0; i < 8; i++) inv.cp[s.cp[i]] = i;
  for (let to = 0; to < 8; to++) inv.co[to] = (3 - (s.co[inv.cp[to]] % 3)) % 3;
  for (let i = 0; i < 12; i++) inv.ep[s.ep[i]] = i;
  for (let to = 0; to < 12; to++) inv.eo[to] = s.eo[inv.ep[to]];
  return inv;
}
function invertMoveList(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    out.push(((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3)));
  }
  return out;
}
function cornerParity(s) {
  let inv = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (s.cp[i] > s.cp[j]) inv++;
  return inv & 1;
}

// ------------------------------------------------------------------ coordinates
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push(new Array(13).fill(0));
  BINOM[n][0] = 1;
  BINOM[n][n] = 1;
  for (let k = 1; k < n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const cnk = (n, k) => (k < 0 || k > n ? 0 : BINOM[n][k]);

function getTwist(s) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + s.co[i];
  return v;
}
function setTwist(s, v) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) {
    s.co[i] = v % 3;
    sum += s.co[i];
    v = (v / 3) | 0;
  }
  s.co[7] = (3 - (sum % 3)) % 3;
}
function getFlip(s) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + s.eo[i];
  return v;
}
function setFlip(s, v) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) {
    s.eo[i] = v % 2;
    sum += s.eo[i];
    v = (v / 2) | 0;
  }
  s.eo[11] = (2 - (sum % 2)) % 2;
}
// Permutation coordinate for a tracked subset of cubies: combination rank of their positions
// times factorial(k) plus the Lehmer rank of the cubies in position order. Scratch buffers are
// reused (calls never nest), keeping table generation allocation-free.
function makePermCoord(tracked, allCubies) {
  const k = tracked.length;
  const fact = FACT[k];
  const idxOf = new Int8Array(12).fill(-1);
  tracked.forEach((cubie, i) => { idxOf[cubie] = i; });
  const others = allCubies.filter((c) => idxOf[c] < 0);
  const posScratch = new Int8Array(6);
  const seqScratch = new Int8Array(6);
  const poolScratch = new Int8Array(6);
  function get(perm) {
    let n = 0;
    for (let p = 0; p < perm.length; p++) {
      const t = idxOf[perm[p]];
      if (t >= 0) {
        posScratch[n] = p;
        seqScratch[n] = t;
        n++;
      }
    }
    if (n !== k) return -1;
    let comb = 0;
    for (let i = 0; i < k; i++) comb += cnk(posScratch[i], i + 1);
    let rank = 0;
    let usedMask = 0;
    for (let i = 0; i < k; i++) {
      const v = seqScratch[i];
      let smaller = 0;
      for (let u = 0; u < v; u++) if (!((usedMask >> u) & 1)) smaller++;
      rank += smaller * FACT[k - 1 - i];
      usedMask |= 1 << v;
    }
    return comb * fact + rank;
  }
  function set(perm, coord) {
    let comb = (coord / fact) | 0;
    let rank = coord % fact;
    for (let i = k - 1; i >= 0; i--) {
      let p = i;
      while (cnk(p + 1, i + 1) <= comb) p++;
      posScratch[i] = p;
      comb -= cnk(p, i + 1);
    }
    for (let i = 0; i < k; i++) poolScratch[i] = i;
    for (let i = 0; i < k; i++) {
      const f = FACT[k - 1 - i];
      const idx = (rank / f) | 0;
      rank -= idx * f;
      seqScratch[i] = poolScratch[idx];
      for (let j = idx; j < k - 1 - i; j++) poolScratch[j] = poolScratch[j + 1];
    }
    let pi = 0;
    let oi = 0;
    for (let p = 0; p < perm.length; p++) {
      if (pi < k && posScratch[pi] === p) {
        perm[p] = tracked[seqScratch[pi]];
        pi++;
      } else {
        perm[p] = others[oi++];
      }
    }
  }
  // Decode a coordinate into ascending positions and the cubies sitting in them (position order).
  function decode(coord, outPos, outCubies) {
    let comb = (coord / fact) | 0;
    let rank = coord % fact;
    for (let i = k - 1; i >= 0; i--) {
      let p = i;
      while (cnk(p + 1, i + 1) <= comb) p++;
      outPos[i] = p;
      comb -= cnk(p, i + 1);
    }
    for (let i = 0; i < k; i++) poolScratch[i] = i;
    for (let i = 0; i < k; i++) {
      const f = FACT[k - 1 - i];
      const idx = (rank / f) | 0;
      rank -= idx * f;
      outCubies[i] = tracked[poolScratch[idx]];
      for (let j = idx; j < k - 1 - i; j++) poolScratch[j] = poolScratch[j + 1];
    }
  }
  return { get, set, decode };
}
const SLICE_CUBIES = [8, 9, 10, 11];
const CORNER6 = [0, 1, 2, 3, 4, 5];
const EDGE6 = [0, 1, 2, 3, 4, 5];
const ALL_CORNERS = [0, 1, 2, 3, 4, 5, 6, 7];
const ALL_EDGES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const FRTOBR_COORD = makePermCoord(SLICE_CUBIES, ALL_EDGES);
const URFTODLF_COORD = makePermCoord(CORNER6, ALL_CORNERS);
const URTODF_COORD = makePermCoord(EDGE6, [0, 1, 2, 3, 4, 5, 6, 7]);
const URTOUL_COORD = makePermCoord([0, 1, 2], ALL_EDGES);
const UBTODF_COORD = makePermCoord([3, 4, 5], ALL_EDGES);
const getFRtoBR = (s) => FRTOBR_COORD.get(s.ep);
const getURFtoDLF = (s) => URFTODLF_COORD.get(s.cp);
const getURtoUL = (s) => URTOUL_COORD.get(s.ep);
const getUBtoDF = (s) => UBTODF_COORD.get(s.ep);
// Merge the two half-edge coordinates into URtoDF (edges 0..5 inside UD positions).
// Only called in the phase-2 subgroup, where the merge is always defined.
const mergePosA = new Int8Array(3);
const mergeCubA = new Int8Array(3);
const mergePosB = new Int8Array(3);
const mergeCubB = new Int8Array(3);
const mergePos = new Int8Array(6);
const mergeCub = new Int8Array(6);
function mergeURtoDF(urtoul, ubtodf) {
  URTOUL_COORD.decode(urtoul, mergePosA, mergeCubA);
  UBTODF_COORD.decode(ubtodf, mergePosB, mergeCubB);
  let i = 0;
  let j = 0;
  for (let n = 0; n < 6; n++) {
    if (j >= 3 || (i < 3 && mergePosA[i] < mergePosB[j])) {
      mergePos[n] = mergePosA[i];
      mergeCub[n] = mergeCubA[i];
      i++;
    } else {
      mergePos[n] = mergePosB[j];
      mergeCub[n] = mergeCubB[j];
      j++;
    }
  }
  let comb = 0;
  for (let n = 0; n < 6; n++) comb += cnk(mergePos[n], n + 1);
  let rank = 0;
  let usedMask = 0;
  for (let n = 0; n < 6; n++) {
    const v = mergeCub[n];
    let smaller = 0;
    for (let u = 0; u < v; u++) if (!((usedMask >> u) & 1)) smaller++;
    rank += smaller * FACT[5 - n];
    usedMask |= 1 << v;
  }
  return comb * 720 + rank;
}
// Edges 0..5 inside the eight UD positions; valid only in the phase-2 subgroup (-1 outside it).
function getURtoDF(s) {
  return URTODF_COORD.get(s.ep.subarray(0, 8));
}
function setURtoDF(s, coord) {
  URTODF_COORD.set(s.ep.subarray(0, 8), coord);
  s.ep[8] = 8; s.ep[9] = 9; s.ep[10] = 10; s.ep[11] = 11;
}

// ------------------------------------------------------------------ tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495;
// Combination rank of the solved slice positions {8,9,10,11}: C(8,1)+C(9,2)+C(10,3)+C(11,4).
const SOLVED_SLICE = 494;
const N_SLICE_PERM = 24;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const PHASE2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IS_PHASE2_MOVE = new Uint8Array(18);
for (const m of PHASE2_MOVES) IS_PHASE2_MOVE[m] = 1;
// Allowed next moves by last face (6 = start): never the same face twice,
// opposite faces only in the order U<D, R<L, F<B.
const NEXT1 = [];
for (let last = 0; last < 7; last++) {
  const list = [];
  for (let face = 0; face < 6; face++) {
    if (last !== 6 && (face === last || face === last - 3)) continue;
    for (let p = 0; p < 3; p++) list.push(face * 3 + p);
  }
  NEXT1.push(Int8Array.from(list));
}
const NEXT2 = [];
for (let last = 0; last < 7; last++) {
  NEXT2.push(Int8Array.from(PHASE2_MOVES.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));
}

const T = {};
function buildMoveTable(size, setFn, getFn) {
  const table = new Int32Array(size * 18);
  const base = solvedState();
  const work = solvedState();
  for (let v = 0; v < size; v++) {
    setFn(base, v);
    for (let m = 0; m < 18; m++) {
      composeInto(work, base, MOVES18[m]);
      table[v * 18 + m] = getFn(work);
    }
  }
  return table;
}
// Phase-1 pruning BFS over (coord, slice), decoded once per state.
function bfsPhase1(coordMove, coordSize) {
  const size = coordSize * N_SLICE;
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  dist[SOLVED_SLICE] = 0;
  queue[tail++] = SOLVED_SLICE;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    const coord = (cur / N_SLICE) | 0;
    const slice = cur % N_SLICE;
    const cbase = coord * 18;
    const sbase = slice * 18;
    for (let m = 0; m < 18; m++) {
      const nxt = coordMove[cbase + m] * N_SLICE + T.sliceMove[sbase + m];
      if (dist[nxt] === 255) {
        dist[nxt] = d;
        queue[tail++] = nxt;
      }
    }
  }
  return dist;
}
// Phase-2 pruning BFS over (coord, slicePerm, parity) under phase-2 moves.
function bfsPhase2(coordMove, coordSize) {
  const size = coordSize * N_SLICE_PERM * 2;
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  dist[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    const parity = cur & 1;
    const tmp = (cur / 2) | 0;
    const sp = tmp % N_SLICE_PERM;
    const coord = (tmp / N_SLICE_PERM) | 0;
    const cbase = coord * 18;
    const sbase = sp * 18;
    for (const m of PHASE2_MOVES) {
      const nxt = (coordMove[cbase + m] * N_SLICE_PERM + T.slicePermMove[sbase + m]) * 2 + (parity ^ (m % 3 === 1 ? 0 : 1));
      if (dist[nxt] === 255) {
        dist[nxt] = d;
        queue[tail++] = nxt;
      }
    }
  }
  return dist;
}
function initTables() {
  if (T.ready) return;
  T.twistMove = buildMoveTable(N_TWIST, (s, v) => setTwist(s, v), getTwist);
  T.flipMove = buildMoveTable(N_FLIP, (s, v) => setFlip(s, v), getFlip);
  T.frtobrMove = buildMoveTable(N_FRTOBR, (s, v) => FRTOBR_COORD.set(s.ep, v), getFRtoBR);
  T.urftodlfMove = buildMoveTable(N_URFTODLF, (s, v) => URFTODLF_COORD.set(s.cp, v), getURFtoDLF);
  T.urtodfMove = buildMoveTable(N_URTODF, setURtoDF, getURtoDF);
  T.urtoulMove = buildMoveTable(1320, (s, v) => URTOUL_COORD.set(s.ep, v), getURtoUL);
  T.ubtodfMove = buildMoveTable(1320, (s, v) => UBTODF_COORD.set(s.ep, v), getUBtoDF);
  // Slice combination transitions (perm-0 representative) and slice-permutation transitions
  // (solved-combination representative), precomputed for the BFS loops.
  T.sliceMove = new Int32Array(N_SLICE * 18);
  for (let slice = 0; slice < N_SLICE; slice++) {
    for (let m = 0; m < 18; m++) T.sliceMove[slice * 18 + m] = (T.frtobrMove[slice * 24 * 18 + m] / 24) | 0;
  }
  T.slicePermMove = new Int32Array(N_SLICE_PERM * 18);
  for (let sp = 0; sp < N_SLICE_PERM; sp++) {
    for (let m = 0; m < 18; m++) T.slicePermMove[sp * 18 + m] = T.frtobrMove[(SOLVED_SLICE * 24 + sp) * 18 + m] % 24;
  }
  T.sliceTwist = bfsPhase1(T.twistMove, N_TWIST);
  T.sliceFlip = bfsPhase1(T.flipMove, N_FLIP);
  T.sliceCornerParity = bfsPhase2(T.urftodlfMove, N_URFTODLF);
  T.sliceEdgeParity = bfsPhase2(T.urtodfMove, N_URTODF);
  T.ready = true;
}

// ------------------------------------------------------------------ search
const MAX_LEN = 20;
const D1_MAX = 12;
const NODES_PER_VIEW = 500000;

function solveView(start, nodeBudget, maxLen = MAX_LEN) {
  initTables();
  const flip0 = getFlip(start);
  const twist0 = getTwist(start);
  const frtobr0 = getFRtoBR(start);
  const slice0 = (frtobr0 / 24) | 0;
  const urftodlf0 = getURFtoDLF(start);
  const urtoul0 = getURtoUL(start);
  const ubtodf0 = getUBtoDF(start);
  const parity0 = cornerParity(start);
  const dist1 = (flip, twist, slice) => Math.max(
    T.sliceFlip[flip * N_SLICE + slice],
    T.sliceTwist[twist * N_SLICE + slice],
  );
  const dist2 = (urtodf, urftodlf, frtobr, parity) => Math.max(
    T.sliceEdgeParity[(urtodf * N_SLICE_PERM + (frtobr % 24)) * 2 + parity],
    T.sliceCornerParity[(urftodlf * N_SLICE_PERM + (frtobr % 24)) * 2 + parity],
  );
  const path = new Int8Array(32);
  let best = null;
  let bestLen = maxLen + 1;
  let nodes = 0;
  let stop = false;
  const flipMove = T.flipMove;
  const twistMove = T.twistMove;
  const sliceMove = T.sliceMove;
  const frtobrMove = T.frtobrMove;
  const urftodlfMove = T.urftodlfMove;
  const urtodfMove = T.urtodfMove;
  const urtoulMove = T.urtoulMove;
  const ubtodfMove = T.ubtodfMove;
  // Per-depth candidate scratch (phase 1 and phase 2 share the move/dist slots).
  const candMove = [];
  const candDist = [];
  const candA = [];
  const candB = [];
  const candC = [];
  const candD = [];
  const candIdx = [];
  for (let d = 0; d < 32; d++) {
    candMove.push(new Int8Array(18));
    candDist.push(new Int8Array(18));
    candA.push(new Int32Array(18));
    candB.push(new Int32Array(18));
    candC.push(new Int32Array(18));
    candD.push(new Int8Array(18));
    candIdx.push(new Int8Array(18));
  }
  // Order candidate indices by (dist, move) with insertion sort on the index array only.
  function sortCandidates(depth, count) {
    const mv = candMove[depth];
    const ds = candDist[depth];
    const ix = candIdx[depth];
    for (let i = 0; i < count; i++) ix[i] = i;
    for (let i = 1; i < count; i++) {
      const cur = ix[i];
      const td = ds[cur];
      const tm = mv[cur];
      let j = i - 1;
      while (j >= 0 && (ds[ix[j]] > td || (ds[ix[j]] === td && mv[ix[j]] > tm))) {
        ix[j + 1] = ix[j];
        j--;
      }
      ix[j + 1] = cur;
    }
  }
  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, lastFace, distHere) {
    if (++nodes > nodeBudget) { stop = true; return false; }
    if (togo === 0) return distHere === 0;
    if (distHere > togo) return false;
    const next = NEXT2[lastFace];
    let count = 0;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const nu = urtodfMove[urtodf * 18 + m];
      const nc = urftodlfMove[urftodlf * 18 + m];
      const nf = frtobrMove[frtobr * 18 + m];
      const np = parity ^ (m % 3 === 1 ? 0 : 1);
      const nd = dist2(nu, nc, nf, np);
      if (nd > togo - 1) continue;
      candMove[depth][count] = m;
      candDist[depth][count] = nd;
      candA[depth][count] = nu;
      candB[depth][count] = nc;
      candC[depth][count] = nf;
      candD[depth][count] = np;
      count++;
    }
    sortCandidates(depth, count);
    const ix = candIdx[depth];
    for (let k = 0; k < count; k++) {
      const ci = ix[k];
      const m = candMove[depth][ci];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, candA[depth][ci], candB[depth][ci], candC[depth][ci], candD[depth][ci], (m / 3) | 0, candDist[depth][ci])) return true;
      if (stop) return false;
    }
    return false;
  }
  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = urftodlfMove[urftodlf * 18 + m];
      frtobr = frtobrMove[frtobr * 18 + m];
      parity ^= m % 3 === 1 ? 0 : 1;
      urtoul = urtoulMove[urtoul * 18 + m];
      ubtodf = ubtodfMove[ubtodf * 18 + m];
    }
    const urtodf = mergeURtoDF(urtoul, ubtodf);
    const lastFace = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, lastFace, d2min)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }
  function phase1(depth, togo, flip, twist, slice, lastFace, distHere) {
    if (++nodes > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      if (distHere === 0 && (depth === 0 || !IS_PHASE2_MOVE[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (distHere > togo) return;
    const next = NEXT1[lastFace];
    let count = 0;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const nf = flipMove[flip * 18 + m];
      const nt = twistMove[twist * 18 + m];
      const ns = sliceMove[slice * 18 + m];
      const nd = dist1(nf, nt, ns);
      if (nd > togo - 1) continue;
      candMove[depth][count] = m;
      candDist[depth][count] = nd;
      candA[depth][count] = nf;
      candB[depth][count] = nt;
      candC[depth][count] = ns;
      candD[depth][count] = 0;
      count++;
    }
    sortCandidates(depth, count);
    const ix = candIdx[depth];
    for (let k = 0; k < count; k++) {
      const ci = ix[k];
      const m = candMove[depth][ci];
      path[depth] = m;
      phase1(depth + 1, togo - 1, candA[depth][ci], candB[depth][ci], candC[depth][ci], (m / 3) | 0, candDist[depth][ci]);
      if (stop) return;
    }
  }
  const d1Start = dist1(flip0, twist0, slice0);
  for (let d1 = d1Start; d1 < bestLen && d1 <= D1_MAX && !stop; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6, d1Start);
  }
  return best;
}

// ------------------------------------------------------------------ views (rotations + inverse)
// Facelet geometry in 3D: each facelet has a cubie position and an outward normal.
// A whole-cube rotation permutes positions/normals and renames colours so centres stay fixed.
const FACELET_POS = [];
const FACELET_NRM = [];
function addFaceCells(faceIdx, normal, cells) {
  cells.forEach((p, k) => {
    FACELET_POS[faceIdx * 9 + k] = p;
    FACELET_NRM[faceIdx * 9 + k] = normal;
  });
}
addFaceCells(0, [0, 1, 0], [[-1, 1, -1], [0, 1, -1], [1, 1, -1], [-1, 1, 0], [0, 1, 0], [1, 1, 0], [-1, 1, 1], [0, 1, 1], [1, 1, 1]]);
addFaceCells(1, [1, 0, 0], [[1, 1, 1], [1, 1, 0], [1, 1, -1], [1, 0, 1], [1, 0, 0], [1, 0, -1], [1, -1, 1], [1, -1, 0], [1, -1, -1]]);
addFaceCells(2, [0, 0, 1], [[-1, 1, 1], [0, 1, 1], [1, 1, 1], [-1, 0, 1], [0, 0, 1], [1, 0, 1], [-1, -1, 1], [0, -1, 1], [1, -1, 1]]);
addFaceCells(3, [0, -1, 0], [[-1, -1, 1], [0, -1, 1], [1, -1, 1], [-1, -1, 0], [0, -1, 0], [1, -1, 0], [-1, -1, -1], [0, -1, -1], [1, -1, -1]]);
addFaceCells(4, [-1, 0, 0], [[-1, 1, -1], [-1, 1, 0], [-1, 1, 1], [-1, 0, -1], [-1, 0, 0], [-1, 0, 1], [-1, -1, -1], [-1, -1, 0], [-1, -1, 1]]);
addFaceCells(5, [0, 0, -1], [[1, 1, -1], [0, 1, -1], [-1, 1, -1], [1, 0, -1], [0, 0, -1], [-1, 0, -1], [1, -1, -1], [0, -1, -1], [-1, -1, -1]]);
const FACE_DIRS = { U: [0, 1, 0], R: [1, 0, 0], F: [0, 0, 1], D: [0, -1, 0], L: [-1, 0, 0], B: [0, 0, -1] };
const dirToLetter = (v) => Object.entries(FACE_DIRS).find(([, d]) => d[0] === v[0] && d[1] === v[1] && d[2] === v[2])[0];
const vecKey = (p, n) => p.join(',') + '|' + n.join(',');
const FACELET_INDEX = new Map(FACELET_POS.map((p, i) => [vecKey(p, FACELET_NRM[i]), i]));

function buildRotations() {
  const rotY = ([x, y, z]) => [z, y, -x];
  const rotX = ([x, y, z]) => [x, -z, y];
  const composeR = (a, b) => (v) => a(b(v));
  const signature = (R) => ['U', 'R', 'F'].map((L) => dirToLetter(R(FACE_DIRS[L]))).join('');
  const list = [];
  const seen = new Set();
  const identity = (v) => v;
  seen.add(signature(identity));
  list.push(identity);
  for (let iter = 0; iter < 6 && list.length < 24; iter++) {
    const fresh = [];
    for (const R of list) {
      for (const G of [rotY, rotX]) {
        const C = composeR(G, R);
        const s = signature(C);
        if (!seen.has(s)) {
          seen.add(s);
          fresh.push(C);
        }
      }
    }
    list.push(...fresh);
  }
  return list.map((R) => {
    const destToSrc = new Array(54);
    for (let src = 0; src < 54; src++) {
      destToSrc[FACELET_INDEX.get(vecKey(R(FACELET_POS[src]), R(FACELET_NRM[src])))] = src;
    }
    const rename = {};
    for (const L of FACE_LETTERS) rename[L] = dirToLetter(R(FACE_DIRS[L]));
    const faceBack = new Array(6);
    for (let f = 0; f < 6; f++) {
      faceBack[f] = FACE_LETTERS.indexOf(Object.keys(rename).find((k) => rename[k] === FACE_LETTERS[f]));
    }
    const toU = Object.keys(rename).find((k) => rename[k] === 'U');
    return { destToSrc, rename, faceBack, toU };
  });
}
const ROTATIONS = buildRotations();
// One rotation per axis (first found for each distinct face brought to U), as in the bench.
const AXIS_ROTATIONS = (() => {
  const picks = [ROTATIONS[0]];
  const used = new Set(['U']);
  for (const t of ROTATIONS) {
    if (!used.has(t.toU)) {
      used.add(t.toU);
      picks.push(t);
    }
    if (picks.length === 3) break;
  }
  return picks;
})();
function rotateFacelets(text, t) {
  const out = new Array(54);
  for (let d = 0; d < 54; d++) out[d] = t.rename[text[t.destToSrc[d]]];
  return out.join('');
}
function unrotateMoves(moves, t) {
  return moves.map((m) => t.faceBack[(m / 3) | 0] * 3 + (m % 3));
}

function solveCube(state) {
  if (isSolvedState(state)) return [];
  const facelets = toFacelets(state);
  let best = null;
  const consider = (moves) => {
    if (!moves) return;
    if (best && moves.length >= best.length) return;
    const check = copyState(state);
    applyMoves(check, moves);
    if (isSolvedState(check)) best = moves;
  };
  for (const t of AXIS_ROTATIONS) {
    const rotated = fromFacelets(rotateFacelets(facelets, t));
    if (!rotated) continue;
    const direct = solveView(rotated, NODES_PER_VIEW);
    if (direct) consider(unrotateMoves(direct, t));
    const inverted = solveView(invertState(rotated), NODES_PER_VIEW);
    if (inverted) consider(unrotateMoves(invertMoveList(inverted), t));
    if (best && best.length <= 14) return best;
  }
  if (!best) {
    // Fallback: one deep view with a looser length cap (still node-budgeted).
    const fallback = solveView(state, NODES_PER_VIEW * 4, 24);
    if (fallback) consider(fallback);
  }
  return best ?? [];
}

// ------------------------------------------------------------------ main
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(INPUT_DIR).sort()) {
  let solution = [];
  try {
    const text = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
    const state = fromFacelets(text);
    if (state) solution = solveCube(state);
  } catch {
    solution = [];
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), solution.map(moveText).join(' ') + '\n');
}
