import assert from 'node:assert/strict'

const firstApex = [0n, 0n, 1n]
const secondApex = [1n, 0n, 2n]
const directionConic = ([x, y, z]) => x * y - z * z
const projectedConic = ([x, y, z]) => 9n * x * y - (y + z) ** 2n

function direction(point, apex) {
  const scale = point[3]
  return apex.map((coordinate, index) => point[index] - coordinate * scale)
}

function cross([x, y, z], [u, v, w]) {
  return [y * w - z * v, z * u - x * w, x * v - y * u]
}

function dot(left, right) {
  return left.reduce((sum, coordinate, index) => sum + coordinate * right[index], 0n)
}

const zeroVector = point => point.every(coordinate => coordinate === 0n)
const marks = [firstApex, secondApex]
let witnessedTargets = 0

for (let z = 3n; z <= 11n; z++) {
  const y = 2n * z - 3n
  const lifted = [(z - 1n) ** 2n, y * y, z * y, y]
  const projected = lifted.slice(0, 3)
  const firstDirection = direction(lifted, firstApex)
  const secondDirection = direction(lifted, secondApex)

  assert.equal(projectedConic(projected), 0n)
  for (const [apex, vector] of [[firstApex, firstDirection], [secondApex, secondDirection]]) {
    assert.equal(directionConic(vector), 0n)
    assert.equal(dot(cross(apex, projected), vector), 0n)
  }

  marks.push(projected, firstDirection, secondDirection)
  witnessedTargets++
}

let maxOnLine = 0
for (let i = 0; i < marks.length; i++) {
  for (let j = i + 1; j < marks.length; j++) {
    const line = cross(marks[i], marks[j])
    assert(!zeroVector(line), `Repeated projective marks at ${i}, ${j}`)
    const onLine = marks.filter(mark => dot(line, mark) === 0n).length
    assert(onLine < 5, `Unexpected line of ${onLine} marks through ${i}, ${j}`)
    maxOnLine = Math.max(maxOnLine, onLine)
  }
}

console.log(JSON.stringify({
  witnessedTargets,
  distinctProjectiveMarks: marks.length,
  validatedDirections: 2 * witnessedTargets,
  maxOnLine,
}))
