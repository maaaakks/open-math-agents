import assert from 'node:assert/strict';

function gcd(a, b) {
  return b === 0n ? a : gcd(b, a % b);
}

function fraction(numerator, denominator = 1) {
  let n = BigInt(numerator);
  let d = BigInt(denominator);
  assert.notEqual(d, 0n);
  if (d < 0n) [n, d] = [-n, -d];
  const divisor = gcd(n < 0n ? -n : n, d);
  return [n / divisor, d / divisor];
}

function add(a, b) {
  return fraction(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
}

function subtract(a, b) {
  return add(a, [-b[0], b[1]]);
}

function multiply(a, b) {
  return fraction(a[0] * b[0], a[1] * b[1]);
}

function divide(a, b) {
  return fraction(a[0] * b[1], a[1] * b[0]);
}

const zero = fraction(0);
const one = fraction(1);
const three = fraction(3);
const four = fraction(4);
const theta = fraction(1001, 1000);
const rayCount = 6;
const packetCount = 5;

const marks = [{ point: [three, zero], role: 'B' }];
const rays = [];
let seed = 17;

function draw() {
  seed = (48271 * seed) % 2147483647;
  return seed;
}

function mix(a, b, t) {
  return a.map((coordinate, i) => add(coordinate, multiply(t, subtract(b[i], coordinate))));
}

function normalizedBiratio(a, c, d, b) {
  return divide(multiply(subtract(d, a), subtract(b, c)), multiply(subtract(b, d), subtract(c, a)));
}

for (let i = 0; i < rayCount; i++) {
  const xc = add(one, fraction(draw() % 31 + 1, 5000));
  const xd = add(fraction(2), fraction(draw() % 41 + 1, 5000));
  const slope = fraction(draw() % 997 + 1, 3600);
  const at = x => [x, multiply(slope, subtract(x, three))];
  const cb = subtract(three, xc);
  const db = subtract(three, xd);
  const fourDb = multiply(four, db);
  const xa = divide(subtract(multiply(xc, fourDb), multiply(cb, xd)), subtract(fourDb, cb));

  assert.deepEqual(normalizedBiratio(xa, xc, xd, three), four);
  const c = at(xc);
  const d = at(xd);
  rays.push({ c, d, v: divide(db, cb) });
  marks.push({ point: at(xa), role: 'A' }, { point: c, role: 'C' }, { point: d, role: 'D' });
}

for (let i = 0; i < packetCount; i++) {
  const a = [fraction(draw() % 161 - 80, 10000), fraction(draw() % 1001 + 11, 2800)];
  marks.push({ point: a, role: 'A' });

  for (const { c, d, v } of rays) {
    const s = add(three, fraction(draw() % 941 + 1, 50000));
    const u = divide(subtract(s, one), s);
    const r = divide(theta, subtract(theta, multiply(u, v)));
    const qd = divide(multiply(four, s), add(s, three));
    const qc = divide(r, subtract(multiply(four, r), three));

    marks.push({ point: mix(a, c, s), role: 'B' }, { point: mix(a, c, qd), role: 'D' });
    marks.push({ point: mix(a, d, r), role: 'B' }, { point: mix(a, d, qc), role: 'C' });

    const gainFromD = divide(r, subtract(r, one));
    assert.deepEqual(multiply(multiply(u, v), gainFromD), theta);
    assert.deepEqual(normalizedBiratio(zero, qc, one, r), four);
    assert.deepEqual(normalizedBiratio(zero, one, qd, s), four);
  }
}

function display(rational) {
  return rational.join('/');
}

function lineKey([x, y], [xOther, yOther]) {
  const line = [subtract(y, yOther), subtract(xOther, x), subtract(multiply(x, yOther), multiply(xOther, y))];
  const first = line.find(coefficient => coefficient[0] !== 0n);
  return line.map(coefficient => display(divide(coefficient, first))).join(',');
}

assert.equal(new Set(marks.map(({ point }) => point.map(display).join(','))).size, marks.length);

const bandCenters = { A: zero, C: one, D: fraction(2), B: three };
for (const { point: [x, y], role } of marks) {
  const yNearby = add(x, divide(y, fraction(100)));
  for (const coordinate of [x, yNearby]) {
    const [n, d] = subtract(coordinate, bandCenters[role]);
    assert.ok(4n * (n < 0n ? -n : n) < d);
  }
}

const pairsByLine = new Map();
for (let i = 0; i < marks.length; i++) {
  for (let j = i + 1; j < marks.length; j++) {
    const key = lineKey(marks[i].point, marks[j].point);
    pairsByLine.set(key, (pairsByLine.get(key) ?? 0) + 1);
  }
}

const maximumPairsPerLine = Math.max(...pairsByLine.values());
const fourPointLines = [...pairsByLine.values()].filter(count => count === 6).length;
assert.equal(maximumPairsPerLine, 6);
assert.ok(fourPointLines >= rayCount * (1 + 2 * packetCount));

console.log(`${marks.length} distinct marks; ${fourPointLines} four-point lines; maximum ${maximumPairsPerLine} pairs on one line.`);
console.log(`${rayCount * packetCount} designated triangles with the exact defect ${display(theta)}.`);
