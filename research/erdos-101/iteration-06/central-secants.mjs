import assert from 'node:assert/strict';

function gcd(a, b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function line([x, y], [s, t]) {
  const coefficients = [y - t, s - x, x * t - y * s];
  const magnitude = coefficients.reduce(gcd, 0n);
  assert.notEqual(magnitude, 0n);
  const sign = coefficients.find(a => a !== 0n) < 0n ? -1n : 1n;
  return coefficients.map(a => sign * a / magnitude).join(',');
}

for (const n of [1, 8, 17, 32]) {
  const origin = [0n, 0n];
  const inner = Array.from({ length: n }, (_, i) => {
    const t = BigInt(i + 1);
    return [t, t * t];
  });
  const outer = inner.map(([x, y]) => [2n * x, 2n * y]);
  const marks = [origin, ...inner, ...outer];
  assert.equal(new Set(marks.map(p => p.join(','))).size, 2 * n + 1);
  const lineMarks = new Map();
  for (let i = 0; i < marks.length; i++) {
    for (let j = i + 1; j < marks.length; j++) {
      const id = line(marks[i], marks[j]);
      if (!lineMarks.has(id)) lineMarks.set(id, new Set());
      lineMarks.get(id).add(i).add(j);
    }
  }
  const maxMarks = Math.max(...[...lineMarks.values()].map(points => points.size));
  assert.ok(maxMarks <= 4);

  const radial = [];
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const key = line(inner[i], outer[j]);
      if (lineMarks.get(key).has(0)) radial.push({ i, j, key });
    }
  }
  assert.equal(radial.length, n);
  let energy = 0;
  for (const a of radial) {
    for (const b of radial) {
      if (a.i !== b.i && a.j !== b.j && a.key !== b.key) energy++;
    }
  }
  assert.equal(energy, n * (n - 1));
  console.log(JSON.stringify({ n, marks: marks.length, maxMarks, radial: radial.length, energy }));
}
