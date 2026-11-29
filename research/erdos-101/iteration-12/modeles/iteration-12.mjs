import assert from 'node:assert/strict';

const cube = Array.from({ length: 8 }, (_, i) => [0, 1, 2].map((j) => BigInt((i >> j) & 1)));
const first = cube.filter((p) => p.reduce((s, x) => s + x, 0n) % 2n === 0n);
const second = cube.filter((p) => !first.includes(p));
const project = (p, i) => p.filter((_, j) => i !== j).join(',');
const moment = (vertices, monomial) => vertices.reduce((s, p) => s + monomial(p), 0n);
for (const axis of [0, 1, 2]) {
  assert.deepEqual(first.map((p) => project(p, axis)).sort(), second.map((p) => project(p, axis)).sort());
}
for (const i of [0, 1, 2]) {
  assert.equal(moment(first, (p) => p[i]), moment(second, (p) => p[i]));
  for (const j of [0, 1, 2]) assert.equal(moment(first, (p) => p[i] * p[j]), moment(second, (p) => p[i] * p[j]));
}
assert.notEqual(moment(first, ([x, y, z]) => x * y * z), moment(second, ([x, y, z]) => x * y * z));
const partial = second.filter((p) => p.some((x) => x !== 1n));
for (const axis of [0, 1, 2]) {
  const full = new Set(first.map((p) => project(p, axis)));
  assert.equal(partial.filter((p) => full.has(project(p, axis))).length, 3);
  assert.notEqual(3n * moment(first, (p) => p[axis]), 4n * moment(partial, (p) => p[axis]));
}
console.log('cube: 3 projections complètes, moments communs jusqu’au degré 2; la version partielle perd même le degré 1');

const diff = (q, r) => q.map((x, i) => x - r[i]);
const cross = (q, r) => [q[1] * r[2] - q[2] * r[1], q[2] * r[0] - q[0] * r[2], q[0] * r[1] - q[1] * r[0]];
const zero = (q) => q.every((x) => x === 0n);
const source = [[0n, 0n, 0n], [0n, 0n, 1n], [0n, 0n, 3n]];
const other = [[1n, 0n, 0n], [1n, 0n, 2n], [1n, 0n, 7n]];
const b = [0n, 0n, 1n];
const dirs = [b, ...source.map((p, i) => diff(other[i], p))];
assert(dirs.every((p) => p[1] === 0n));
assert(dirs.every((p, i) => dirs.slice(i + 1).every((q) => !zero(cross(p, q)))));
const equalOffset = diff([1n, 0n, 1n], source[1]);
assert(zero(diff(equalOffset, dirs[1])));
console.log('paires parallèles: quatre directions distinctes sur une droite; dégénérescence = parallélogramme exact');

function gcd(a, b) {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) [x, y] = [y, x % y];
  return x;
}

const circle = [[1n, 0n, 1n]];
for (let i = 1; i < 30; i += 1) {
  const [x, y, w] = circle[i - 1];
  circle.push([3n * x - 4n * y, 4n * x + 3n * y, 5n * w]);
}
assert(circle.every(([x, y, w]) => x * x + y * y === w * w));
const directions = new Map();
for (let i = 0; i < circle.length; i += 1) {
  for (let j = i + 1; j < circle.length; j += 1) {
    const [x, y, w] = circle[i];
    const [xx, yy, ww] = circle[j];
    let dx = xx * w - x * ww;
    let dy = yy * w - y * ww;
    const factor = gcd(dx, dy);
    assert(factor > 0n);
    dx /= factor;
    dy /= factor;
    if (dx < 0n || (dx === 0n && dy < 0n)) [dx, dy] = [-dx, -dy];
    const key = [dx, dy, 0n].join(',');
    directions.set(key, (directions.get(key) ?? 0) + 1);
  }
}
const rich = [...directions.values()].filter((d) => d >= 8).length;
assert.equal(directions.size, 57);
assert.equal(rich, 29);
console.log({ richCenters: { rationalCirclePoints: circle.length, collinearCentersWithAtLeast8Secants: rich } });
