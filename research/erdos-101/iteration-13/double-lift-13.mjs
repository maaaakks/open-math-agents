import assert from 'node:assert/strict';

function determinant(rows) {
  if (rows.length === 1) return rows[0][0];
  return rows[0].reduce((total, x, j) => {
    const minor = rows.slice(1).map((row) => row.filter((_, i) => i !== j));
    return total + (j % 2 === 0 ? 1n : -1n) * x * determinant(minor);
  }, 0n);
}

const heights = (x, y) => [x, y, 1n, (y + 1n) * x, (y * y + 2n) * (x - 3n)];
const values = [0n, 1n, 2n, 3n];
const points = values.flatMap((y) => values.map((x) => heights(x, y)));

for (let i = 0; i < points.length; i += 1) {
  for (let j = i + 1; j < points.length; j += 1) {
    const onLine = points.filter((p) =>
      determinant([points[i], points[j], p].map((row) => row.slice(0, 3))) === 0n);
    assert(onLine.length <= 4);
  }
}

const independent = [heights(0n, 0n), heights(0n, 1n), heights(0n, 2n),
  heights(1n, 0n), heights(1n, 1n)];
assert.notEqual(determinant(independent), 0n);

for (const y of values) {
  const a = heights(0n, y);
  const b = heights(3n, y);
  assert.equal(a[3], 0n);
  assert.notEqual(a[4], 0n);
  assert.notEqual(b[3], 0n);
  assert.equal(b[4], 0n);
  for (const x of [1n, 2n]) {
    const c = heights(x, y);
    for (let i = 0; i < c.length; i += 1) {
      assert.equal(3n * c[i], (3n - x) * a[i] + x * b[i]);
    }
    for (let i = 0; i < 3; i += 1) {
      // In the h_B chart, c_v - a_v = c_u * b_v.
      assert.equal((c[i] * a[4] - a[i] * c[4]) * b[3], c[3] * a[4] * b[i]);
    }
  }
}
console.log('16 marques sans cinq, 4 porteuses et un relèvement combiné de rang homogène 5.');
