// Compare one spelling through JSON.parse and through ordinary Script syntax.
// Only generated literals enter the Script. No supplied program text is read.
import vm from 'node:vm'
let state = 0x32dbacd9
function pick(list) {
  state = (Math.imul(state,1664525) + 1013904223) >>> 0
  return list[(state >>> 8) % list.length]
}
const texts = [
  'null','true','false','-0','1e-400','1e400','1.254e+23','1e-6','1e-7','1e20','1e21',
  '5e-324','-2.2250738585072014e-308','1.7976931348623157e308',
  '9007199254740993','9007199254740995','0.10000000000000001','1.25e-001',
  '"\\ud800"','"\\udfff"','"\\ud800\\uDC00"','"\\udfff\\ud800"','"\\u0000\\r\\f\\b\\n\\t"',
  '"\\u005c\\u0022"','"\\/\\/😀"','"a\u2028b\u2029"','"e\u0301"',
  '""','"new.target"','"use strict"','"\\u0073uper"'
]
const names = ['"z"','"a"','"\\u0061"','"2"','"10"','"01"','"-0"','"4294967294"',
  '"4294967295"','"💡"','"__proto__"','"\\u005f_proto__"','"toJSON"','"constructor"',
  '"get"','"async"','"super"','"\\u0000"','"\\ud800"']
function literal(depth) {
  if (!depth || pick([true,true,false])) return pick(texts)
  const object = pick([true,false])
  const count = pick([0,1,2,3,4])
  const elements = Array.from({length:count}, () =>
    (object ? pick(names)+' : ' : '') + literal(depth-1))
  return object ? '{'+elements.join(', ')+'}' : '['+elements.join(', ')+']'
}
const inputs = new Set([...texts,'[]','{}','{"__proto__":null,"b":2}',
  '{"__proto__":{},"\\u005f_proto__":null}', '{"a":0,"\\u0061":42}',
  '{"0":1,"5":3,"02":4,"1":true,"4294967295":0,"4294967294":-1}',
  '{"x":{"__proto__":false,"__proto__":true}}'])
for (let i = 0; i < 450; ++i) inputs.add(literal(4))
for (const input of inputs) {
  const json = JSON.stringify(JSON.parse(input))
  let expr
  try { expr = JSON.stringify(vm.runInNewContext('('+input+');')) }
  catch (e) {
    if (e.name !== 'SyntaxError') throw e
    expr = 'SyntaxError'
  }
  process.stdout.write([input,json,expr].join('\t')+'\n')
}
