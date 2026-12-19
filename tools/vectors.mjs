// Independent smoke tests only. The formalization never imports these results.
const view = new DataView(new ArrayBuffer(8))
function decode(bits) {
  view.setBigUint64(0, bits)
  return view.getFloat64(0)
}
function encode(n) {
  view.setFloat64(0, n)
  return view.getBigUint64(0)
}
let seed = 0x6094bebb77ba2391n
function draw() {
  seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n)
  return seed
}
const edges = [0, -0, NaN, Infinity, -Infinity, Number.MIN_VALUE, -Number.MIN_VALUE,
  2 ** -1022, 2 ** -1022 - Number.MIN_VALUE, Number.MAX_VALUE, -Number.MAX_VALUE,
  2 ** 53, -1, 1, 1 + Number.EPSILON, 31, -32, 0.1, -0.3, 65520, 2 ** -25].map(encode)
const half = typeof Math.f16round === 'function'
function pair(a, b) {
  const x = decode(a), y = decode(b)
  const results = [x + y, x - y, x * y, x / y, x % y, x << y, x >> y, x >>> y,
    x & y, x ^ y, x | y, ~x, Math.fround(x), Math.sqrt(x), Math.abs(x),
    Math.round(x), Math.floor(x), Math.ceil(x), Math.trunc(x), Math.sign(x), Math.clz32(x),
    Math.min(x,y), Math.max(x,y), Math.imul(x,y)]
  if (half) results.push(Math.f16round(x))
  console.log(['N', a, b, ...results.map(encode)].join(' '))
}
for (const a of edges) for (const b of edges) pair(a,b)
for (let i=0; i<512; i++) pair(draw(), draw())
for (let i=0; i<128; i++) {
  const x = BigInt.asIntN(128, draw() << 64n | draw()), y = BigInt.asIntN(64, draw()) || 1n
  const k = draw() % 257n - 128n
  console.log(['B', x, y, k, x & y, x ^ y, x | y, ~x, x / y, x % y, x << k, x >> k].join(' '))
}
for (const ms of [-8640000000000000, -2203977600000, -1, 0, 951782400000, 8640000000000000,
  ...Array.from({length: 256}, () => Number(draw() % 17280000000000001n - 8640000000000000n))]) {
  const d = new Date(ms)
  console.log(['D', ms, d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate(), d.getUTCDay(),
    d.getUTCHours(), d.getUTCMinutes(), d.getUTCSeconds(), d.getUTCMilliseconds()].join(' '))
}
