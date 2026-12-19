// Exact fractional/precision counts only. Omitted precision and the >= 1e21
// fallback use shortest-representation choices checked in Lean separately.
import { execFileSync } from 'node:child_process'

const view = new DataView(new ArrayBuffer(8))
function bits(x) {
  view.setFloat64(0, x)
  return view.getBigUint64(0)
}
const edges = [
  0n, 1n, 2n, 3n, 2n**52n-1n, 2n**52n, 2n**52n+1n, 2047n*2n**52n-1n,
  ...[0.1, 0.3, 0.5, 1, 1.25, 1.35, 2.55, 2.675, 9.5, 9.99, 10, 99.95, 999.99,
    1e-5, 1e-6, 1e-7, 1e20, 1e21, 1000000000000000128, 999999999999999900000].map(bits)
]
// Keep the seeded magnitude sample used for the original comparison.
const sample = execFileSync('python3', ['-c', `
import random
rng = random.Random(301)
for _ in range(500):
    print(rng.randrange(2047 * 2**52))
`], {encoding: 'utf8'}).trim().split('\n').map(BigInt)

for (const magnitude of [...edges, ...sample]) {
  view.setBigUint64(0, magnitude)
  const x = view.getFloat64(0)
  for (const negative of [false, true]) {
    const n = negative ? -x : x
    const expected = []
    for (const d of [0, 1, 2, 5, 15, 16, 17, 20, 50, 99, 100]) {
      expected.push(n.toExponential(d))
      if (Math.abs(n) < 1e21) expected.push(n.toFixed(d))
      if (d > 0) expected.push(n.toPrecision(d))
    }
    console.log([bits(n), ...expected].join(' '))
  }
}
