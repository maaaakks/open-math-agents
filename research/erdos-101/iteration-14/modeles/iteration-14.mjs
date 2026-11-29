import assert from 'node:assert/strict';

const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a, b) => a.reduce((sum, x, i) => sum + x * b[i], 0n);
const difference = (a, b) => a.map((x, i) => x - b[i]);
const zero = (v) => v.every((x) => x === 0n);
const at = (x, z) => [x, z, 1n];

const q = at(0n, 0n);
const c = at(0n, 1n);
const t = at(3n, 3n);
const qExtra = at(-3n, -1n);
const cExtra = at(1n, 1n);
const tExtra = at(0n, 2n);
const bQC = difference(c, q);
const bQT = difference(t, q);
const bCT = difference(t, c);
const marks = [q, c, t, qExtra, cExtra, tExtra, bQC, bQT, bCT];
const carriers = [[q, c, tExtra, bQC], [q, cExtra, t, bQT], [qExtra, c, t, bCT]];
for (let i = 0; i < marks.length; i += 1) {
  for (let j = i + 1; j < marks.length; j += 1) {
    const line = cross(marks[i], marks[j]);
    assert(!zero(line));
    assert(marks.filter((p) => dot(line, p) === 0n).length <= 4);
  }
}
for (const [a, b, cOnLine, direction] of carriers) {
  const line = cross(a, b);
  assert.equal(dot(line, cOnLine), 0n);
  assert.equal(dot(line, direction), 0n);
  assert.equal(marks.filter((p) => dot(line, p) === 0n).length, 4);
  assert(a[1] < b[1] && b[1] < cOnLine[1]);
}
assert.notEqual(dot(cross(q, c), t), 0n);
assert(bQC[0] * bQT[1] < bQT[0] * bQC[1]);
assert(bQT[0] * bCT[1] < bCT[0] * bQT[1]);
assert.equal(marks.filter((p) => p[2] === 0n).length, 3);
console.log('Triangle relâché orienté: 3 vraies branches, 3 directions ordonnées, aucun quatrième point de B.');

const spatial = (p) => [p[0], 0n, p[1]];
const u = spatial(bQC);
const normalT = [3n, 0n, 3n];
assert(zero(cross(normalT, spatial(bQT))));
assert(zero(cross(difference(normalT, u), spatial(bCT))));
for (const [anchor, scalar] of [[[0n, 0n, 0n], 1n], [[11n, 2n, 17n], 2n]]) {
  const imageC = anchor.map((x, i) => x + scalar * u[i]);
  const imageT = anchor.map((x, i) => x + scalar * normalT[i]);
  assert(zero(cross(difference(imageC, anchor), spatial(bQC))));
  assert(zero(cross(difference(imageT, anchor), spatial(bQT))));
  assert(zero(cross(difference(imageT, imageC), spatial(bCT))));
}
console.log('Gel des directions: deux translations et échelles retrouvent le même vecteur normalisé de t.');

function gcd(a, b) {
  let x = a;
  let y = b;
  while (y !== 0) [x, y] = [y, x % y];
  return x;
}

const m = 100;
const keys = new Set();
let primitiveDirections = 0;
for (let u = Math.floor(m / 4) + 1; u <= Math.floor(3 * m / 10); u += 1) {
  for (let v = Math.floor(m / 4) + 1; v <= Math.floor(3 * m / 10); v += 1) {
    if (gcd(u, v) !== 1) continue;
    primitiveDirections += 1;
    for (let x = 1; x <= Math.floor(m / 10); x += 1) {
      for (let y = 1; y <= Math.floor(m / 10); y += 1) {
        assert(x - u < 1 && x + 4 * u > m);
        assert(x + 3 * u <= m && y + 3 * v <= m);
        const key = [u, v, v * x - u * y].join(',');
        assert(!keys.has(key));
        keys.add(key);
      }
    }
  }
}
assert.equal(keys.size, primitiveDirections * Math.floor(m / 10) ** 2);
console.log({ integerGrid: { marks: m * m, primitiveDirections, exactFourLinesVerified: keys.size, noFiveSubsetUpperBound: 4 * m } });

let doubleCrosses = 0;
for (let c0 = 1; c0 <= 6; c0 += 1) {
  for (let t0 = c0 + 1; t0 <= 7; t0 += 1) {
    for (let c1 = 1; c1 <= 6; c1 += 1) {
      for (let t1 = c1 + 1; t1 <= 7; t1 += 1) {
        const first = [0, c0, t0];
        const second = [0, c1, t1];
        const bySlope = new Map();
        for (let i = 0; i < 3; i += 1) {
          for (let j = 0; j < 3; j += 1) {
            if (i === j) continue;
            const slope = second[j] - first[i];
            if (!bySlope.has(slope)) bySlope.set(slope, []);
            bySlope.get(slope).push([i, j]);
          }
        }
        for (const pairs of bySlope.values()) {
          assert(pairs.length <= 2);
          if (pairs.length === 2) {
            doubleCrosses += 1;
            const key = pairs.map((pair) => pair.join('')).join(',');
            assert(key === '01,12' || key === '10,21');
          }
        }
      }
    }
  }
}
console.log({ twoDirectionCrosses: { casesWithTwoCrosses: doubleCrosses } });
