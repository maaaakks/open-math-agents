import assert from 'node:assert/strict';

const cross = (a, b) => [
  a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0],
];
const dot = (a, b) => a.reduce((sum, x, i) => sum + x * b[i], 0n);
const diff = (a, b) => a.map((x, i) => x - b[i]);
const zero = (v) => v.every((x) => x === 0n);
const at = (x, z) => [x, 0n, z, 1n];
const direction = (a, b) => diff(a, b);
const chart = (p) => [p[0], p[2], p[3]];

const q = at(0n, 0n);
const c = at(0n, 1n);
const t = at(0n, 3n);
const qPrime = at(1n, 0n);
const cPrime = at(1n, 2n);
const tPrime = at(1n, 7n);
const bridge = at(2n, 4n);
const b = [0n, 0n, 1n, 0n];
const bPrime = direction(cPrime, q);
const points = [q, c, t, qPrime, cPrime, tPrime, bridge, b, bPrime];
const carriers = [[q, c, t, b], [qPrime, cPrime, tPrime, b], [q, cPrime, bridge, bPrime]];

for (let i = 0; i < points.length; i += 1) {
  for (let j = i + 1; j < points.length; j += 1) {
    const line = cross(chart(points[i]), chart(points[j]));
    assert(!zero(line));
    assert(points.filter((p) => dot(line, chart(p)) === 0n).length <= 4);
  }
}
for (const [a, bOnLine, ...marks] of carriers) {
  const line = cross(chart(a), chart(bOnLine));
  assert(marks.every((p) => dot(line, chart(p)) === 0n));
  assert.equal(points.filter((p) => dot(line, chart(p)) === 0n).length, 4);
}

function checkDistinctCollinearDirections(directions) {
  assert(directions.every((p) => p[1] === 0n && p[3] === 0n));
  assert(directions.every((p, i) => directions.slice(i + 1).every((s) => !zero(cross(p, s)))));
}

const quotient = [b, bPrime, direction(qPrime, q), direction(cPrime, c), direction(tPrime, t)];
checkDistinctCollinearDirections(quotient);
console.log('3 vraies branches spatiales sur 9 points sans cinq, puis 5 marques distinctes sur la droite du quotient.');

const allCrosses = [b, bPrime, direction(tPrime, q), direction(c, qPrime), direction(t, qPrime)];
checkDistinctCollinearDirections(allCrosses);
console.log('Les quatre paires croisées de l’ordre Q<C<T imposeraient 5 directions B sur une seule droite.');
