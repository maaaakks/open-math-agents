import assert from 'node:assert/strict';

const det = (a, b, c) => a[0] * (b[1] * c[2] - b[2] * c[1]) -
  a[1] * (b[0] * c[2] - b[2] * c[0]) +
  a[2] * (b[0] * c[1] - b[1] * c[0]);
const at = (x, y) => [x, y, 1n];

function gain(from, to, pivot) {
  const i = from[0] !== pivot[0] ? 0 : 1;
  return [to[i] - pivot[i], from[i] - pivot[i]];
}

for (const aligned of [true, false]) {
  const a = at(0n, 0n);
  const c = at(3n, 0n);
  const d = at(0n, 3n);
  const pivots = [at(4n, 0n), at(2n, 1n), at(0n, aligned ? 2n : 4n)];
  const extras = [at(1n, 0n), at(1n, 2n), at(0n, 1n)];
  const points = [a, c, d, ...pivots, ...extras];
  const sides = [[a, c], [c, d], [d, a]];
  const gains = sides.map(([from, to], i) => {
    assert.equal(det(from, to, pivots[i]), 0n);
    assert.equal(det(from, to, extras[i]), 0n);
    return gain(from, to, pivots[i]);
  });
  for (let i = 0; i < points.length; i += 1) {
    for (let j = i + 1; j < points.length; j += 1) {
      assert(points.filter((p) => det(points[i], points[j], p) === 0n).length <= 4);
    }
  }
  assert.equal(det(...pivots) === 0n, aligned);
  const numerator = gains.reduce((value, [num]) => value * num, 1n);
  const denominator = gains.reduce((value, [, den]) => value * den, 1n);
  assert.equal(numerator === denominator, aligned);
}

const size = 11;
const inRole = Array.from({ length: size }, (_, i) => i);
const cWeight = (c) => BigInt(41 + c);
const dWeight = (d) => BigInt(71 + d);
const aWeight = (a, c, changed) => BigInt(11 + a + (changed && a !== 0 && c < 5 ? 1 : 0));

for (const changed of [false, true]) {
  // The true carriers (a,c,a+c mod size) give an edge-disjoint triangle packing.
  const ac = inRole.map((a) => inRole.map((c) => [cWeight(c), aWeight(a, c, changed)]));
  const ad = inRole.map((a) => inRole.map((d) =>
    [dWeight(d), aWeight(a, (d - a + size) % size, changed)]));
  const cd = inRole.map((c) => inRole.map((d) => [dWeight(d), cWeight(c)]));
  const balanced = (a, c, d) => ac[a][c][0] * cd[c][d][0] * ad[a][d][1] ===
    ac[a][c][1] * cd[c][d][1] * ad[a][d][0];
  let count = 0;
  let modal = 0;
  for (const a of inRole) {
    const classes = new Map();
    for (const c of inRole) {
      assert(balanced(a, c, (a + c) % size));
      const height = aWeight(a, c, changed);
      classes.set(height, (classes.get(height) ?? 0) + 1);
      for (const d of inRole) {
        assert(balanced(0, c, d));
        if (balanced(a, c, d)) count += 1;
      }
    }
    modal += Math.max(...classes.values());
  }
  assert.equal(count, changed ? 731 : 1331);
  assert.equal(modal, changed ? 71 : 121);
  assert(count <= size * modal);
}
console.log('Deux triangles réels sans cinq et deux graphes de gains vérifiés exactement.');
