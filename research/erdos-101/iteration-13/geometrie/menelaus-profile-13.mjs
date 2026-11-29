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

function display(a) {
  return a.join('/');
}

const zero = fraction(0);
const one = fraction(1);
const two = fraction(2);
const three = fraction(3);
const four = fraction(4);

const pivotAC = fraction(31, 10);
const pivotAD = fraction(8, 5);
const pivotCD = fraction(23, 10);
const fourthAC = divide(multiply(four, pivotAC), add(pivotAC, three));
const fourthAD = divide(pivotAD, subtract(multiply(four, pivotAD), three));
const fourthCD = divide(pivotCD, subtract(four, multiply(three, pivotCD)));

function radialProfile(parameter) {
  return multiply(parameter, subtract(parameter, one));
}

const profiles = [
  [zero, zero, 'A'],
  [one, zero, 'C'],
  [two, zero, 'D'],
  [pivotAC, radialProfile(pivotAC), 'B_AC'],
  [fourthAC, radialProfile(fourthAC), 'Q_D'],
  [multiply(two, pivotAD), radialProfile(pivotAD), 'B_AD'],
  [multiply(two, fourthAD), radialProfile(fourthAD), 'Q_C'],
  [add(one, pivotCD), radialProfile(pivotCD), 'B_CD'],
  [add(one, fourthCD), radialProfile(fourthCD), 'Q_A'],
];

assert.equal(new Set(profiles.map(([t]) => display(t))).size, 9);

function quadraticValue(data, t) {
  return data.reduce((sum, [x, y], j) => {
    const term = data.reduce((product, [u], i) => {
      if (i === j) return product;
      return multiply(product, divide(subtract(t, u), subtract(x, u)));
    }, y);
    return add(sum, term);
  }, zero);
}

let checked = 0;
for (const mask of Array.from({ length: 1 << profiles.length }, (_, i) => i)) {
  const subset = profiles.filter((_, i) => (mask & (1 << i)) !== 0);
  if (subset.length !== 5) continue;
  const interpolant = subset.slice(0, 3);
  assert.ok(subset.slice(3).some(([t, y]) => display(quadraticValue(interpolant, t)) !== display(y)));
  checked++;
}
assert.equal(checked, 126);

function gain(pivot) {
  return divide(subtract(pivot, one), pivot);
}

const cycle = divide(multiply(gain(pivotAC), gain(pivotCD)), gain(pivotAD));
assert.equal(display(cycle), '728/713');

function normalize(x, a, c, b) {
  const position = divide(subtract(x, a), subtract(b, x));
  const unit = divide(subtract(b, c), subtract(c, a));
  return multiply(position, unit);
}

assert.equal(display(normalize(fourthAC, zero, one, pivotAC)), '4/1');
assert.equal(display(normalize(one, fourthCD, zero, pivotCD)), '4/1');
assert.equal(display(normalize(one, zero, fourthAD, pivotAD)), '4/1');

console.table(profiles.map(([t, h, label]) => ({ label, t: display(t), h: display(h) })));
console.log(`Checked ${checked} subsets of five. Cyclic pivot gain ${display(cycle)}.`);
