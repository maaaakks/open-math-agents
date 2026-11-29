import assert from 'node:assert/strict';

const determinant = (a, b, c) => a[0] * (b[1] * c[2] - b[2] * c[1]) -
  a[1] * (b[0] * c[2] - b[2] * c[0]) +
  a[2] * (b[0] * c[1] - b[1] * c[0]);
const vertical = [0n, 1n, 0n];
const horizontal = [1n, 0n, 0n];
const length = 9;

function path(q, r) {
  return Array.from({ length }, (_, index) => {
    const i = BigInt(index + 1);
    return {
      a: [q ** i, r ** (i - 1n), 1n],
      d: [q ** i, r ** i, 1n],
      c: [q ** i, r ** (i + 1n), 1n],
    };
  });
}

const q = 2n;
const r = 3n;
const asymmetric = path(q, r);
const points = [vertical, horizontal, ...asymmetric.flatMap(({ a, c, d }) => [a, c, d])];
for (const { a, c, d } of asymmetric) {
  assert.equal(determinant(vertical, a, d), 0n);
  assert.equal(determinant(vertical, c, d), 0n);
  assert.equal((1n + r) * (d[1] - a[1]), c[1] - a[1]);
}
for (let i = 1; i < length - 1; i += 1) {
  const { c } = asymmetric[i - 1];
  const { d } = asymmetric[i];
  const { a } = asymmetric[i + 1];
  assert.equal(determinant(horizontal, a, d), 0n);
  assert.equal(determinant(horizontal, c, d), 0n);
  assert.equal((1n + q) * (d[0] - a[0]), q * (c[0] - a[0]));
}
for (let i = 0; i < points.length; i += 1) {
  for (let j = i + 1; j < points.length; j += 1) {
    assert(points.filter((p) => determinant(points[i], points[j], p) === 0n).length <= 4);
  }
}

const complementary = path(q, q).slice(1, 6).map(({ d }) => d);
assert(complementary.every((p) => determinant(complementary[0], complementary[1], p) === 0n));
console.log('Chemin asymétrique avec 29 marques sans cinq, cinq cibles alignées quand q=r.');
