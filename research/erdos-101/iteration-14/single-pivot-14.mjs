import assert from 'node:assert/strict'

const add = (left, right) => left.map((coordinate, index) => coordinate + right[index])
const scale = (multiplier, vector) => vector.map(coordinate => multiplier * coordinate)
const subtract = (left, right) => add(left, scale(-1n, right))
const homogeneous = vector => [...vector, 1n]
const atInfinity = vector => [...vector, 0n]

function liesOnLine(first, second, candidate) {
  for (let i = 0; i < 2; i++) {
    for (let j = i + 1; j < 3; j++) {
      for (let k = j + 1; k < 4; k++) {
        const minor = first[i] * (second[j] * candidate[k] - second[k] * candidate[j])
          - first[j] * (second[i] * candidate[k] - second[k] * candidate[i])
          + first[k] * (second[i] * candidate[j] - second[j] * candidate[i])
        if (minor !== 0n) return false
      }
    }
  }
  return true
}

function sameMark(first, second) {
  return first.every((value, i) => second.every((other, j) => value * other === first[j] * second[i]))
}

function weightedMark(first, second, numerator, denominator) {
  return add(scale(denominator - numerator, homogeneous(first)), scale(numerator, homogeneous(second)))
}

const u = [1n, 0n, 1n]
const sources = [[0n, 1n, 1n], [0n, 0n, 1n]]
const centers = [[13n, 11n, 47n], [29n, 53n, 19n], [-7n, 91n, 42n], [61n, -37n, 12n]]
const alternateDirection = subtract(scale(2n, sources[0]), u)
const directions = [u, ...sources, ...sources.map(source => subtract(source, u)), alternateDirection]
  .map(atInfinity)
const finite = []
const carriers = []
let triangles = 0
const modes = sources.map(() => new Map())

for (const [index, q] of centers.entries()) {
  const slope = BigInt(index + 3)
  const c = add(q, scale(slope, u))
  const qMark = homogeneous(q)
  const cMark = homogeneous(c)
  const onQC = weightedMark(q, c, 4n, 5n)
  finite.push(qMark, cMark, onQC)
  carriers.push([qMark, cMark, onQC, directions[0]])

  for (const [sourceIndex, source] of sources.entries()) {
    const alternate = index === 3 && sourceIndex === 0
    const scaledSource = alternate ? scale(2n, source) : source
    const crossingIndex = alternate ? 5 : 3 + sourceIndex
    const t = add(q, scale(slope, scaledSource))
    const tMark = homogeneous(t)
    const onQT = weightedMark(q, t, 2n, 7n)
    const onCT = weightedMark(c, t, -3n, 11n)

    assert(!liesOnLine(qMark, cMark, tMark))
    assert(liesOnLine(directions[0], directions[1 + sourceIndex], directions[crossingIndex]))
    assert.deepEqual(subtract(t, q), scale(slope, scaledSource))
    assert.deepEqual(subtract(t, c), scale(slope, directions[crossingIndex].slice(0, 3)))

    finite.push(tMark, onQT, onCT)
    carriers.push([qMark, tMark, onQT, directions[1 + sourceIndex]])
    carriers.push([cMark, tMark, onCT, directions[crossingIndex]])
    const choices = modes[sourceIndex]
    choices.set(crossingIndex, (choices.get(crossingIndex) ?? 0) + 1)
    triangles++
  }
}

const marks = [...finite, ...directions]
for (const [first, second, ...otherMarks] of carriers) {
  assert(otherMarks.every(mark => liesOnLine(first, second, mark)))
  assert.equal(marks.filter(mark => liesOnLine(first, second, mark)).length, 4)
}

let maxOnLine = 0
for (let i = 0; i < marks.length; i++) {
  for (let j = i + 1; j < marks.length; j++) {
    assert(!sameMark(marks[i], marks[j]), `Repeated marks ${i}, ${j}`)
    const count = marks.filter(mark => liesOnLine(marks[i], marks[j], mark)).length
    maxOnLine = Math.max(maxOnLine, count)
  }
}
assert.equal(maxOnLine, 4)

let maxConcurrent = 0
for (let i = 0; i < centers.length; i++) {
  for (let j = i + 1; j < centers.length; j++) {
    const denominator = BigInt(i - j)
    const inputNumerator = subtract(centers[j], centers[i])
    const imageNumerator = add(scale(denominator, centers[i]), scale(BigInt(i + 3), inputNumerator))
    const count = centers.filter((center, k) => {
      const value = add(scale(denominator, center), scale(BigInt(k + 3), inputNumerator))
      return value.every((coordinate, axis) => coordinate === imageNumerator[axis])
    }).length
    maxConcurrent = Math.max(maxConcurrent, count)
  }
}
assert.equal(maxConcurrent, 2)
assert.deepEqual(modes.map(choices => choices.size), [2, 1])
const modalTriangles = modes.reduce((sum, choices) => sum + Math.max(...choices.values()), 0)
assert.equal(modalTriangles, 7)

console.log(JSON.stringify({ marks: marks.length, carriers: carriers.length, triangles,
  maxOnLine, modalTriangles, fixedDirections: sources.length, distinctHomotheties: centers.length,
  maxConcurrent }))
