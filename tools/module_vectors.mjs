// The reference engine receives only these fixed source graphs. The host
// resolves specifiers by exact string identity without file or network IO.
import vm from 'node:vm'
const suites = [
  ['export const x=await Promise.resolve(42).then();export const y=await Promise.reject(7).then().catch(v=>v+1);'],
  ['export const x=await Promise.allSettled([Promise.resolve(2),Promise.reject(3),4]);'],
  ['export const x=await Promise.any([Promise.reject(0),3]);export const y=await Promise.race([4,5]);'],
  ['export const x=await Promise.any([Promise.reject(1),Promise.reject(2)]).catch(e=>[e.name,e.errors]);'],
  ['let a=[];let p=Promise.resolve(7).finally(()=>a.push(1));a.push(2);export const x=[await p,a];'],
  ['let a=[];function* g(){try{yield 0;}finally{a.push("closed");throw 9;}}class P extends Promise{static resolve(){throw 7;}}export const x=await P.all(g()).catch(e=>[e,a]);'],
  ['let c=Promise.withResolvers();c.resolve(2);c.reject(4);export const v=await c.promise;'],
  ['let x=await Promise.try((a,b)=>a+b,20,22);export default x;'],
  ['import f, {f as same} from "d";export const result=[f(4),f===same,f.name];', 'd', 'export default function f(n){return n*n;}export {f};'],
  ['import C,{C as same} from "d";export const result=[new C().v,C===same,C.name];', 'd', 'export default class C {v=9;}export {C};'],
  ['import f from "d";export const result=await f();', 'd', 'export default async function job(){return 11;}'],
  ['import f from "d";export const result=f().next().value;', 'd', 'export default function* gen(){yield 23;}'],
  ['import f from "d";export const result=(await f().next()).value;', 'd', 'export default async function* gen(){yield 19;}'],
  ["let a=new Int32Array(new SharedArrayBuffer(4));let w=Atomics.waitAsync(a,0,0,5);export let count=Atomics.notify(a,0);export let result=await w.value;export let again=Atomics.notify(a,0);"],
  ["let a=new Int32Array(new SharedArrayBuffer(4));let w=Atomics.waitAsync(a,0,0);await 0;export let count=Atomics.notify(a,0);export let result=await w.value;"],
  ["let a=new Int32Array(new SharedArrayBuffer(4));Atomics.store(a,0,7);await 0;export let before=Atomics.add(a,0,5);export let after=Atomics.load(a,0);"],
  ["export let v=0; {let x=1;await 0;v=x+1;}"],
  ["export let v=0;for(let x=0;x<3;x++)v+=await x;"],
  ["export let v=0;for(const x of [1,2])v+=await x;"],
  ["export let v=0;for await(const x of [1,2])v+=x;"],
  ["class C{constructor(x){this.x=x;}}export let v=await new C(2).x;"],
  ["export let v=1;v=await eval(\"v+2\");"],
  ["export let v=await Function(\"return 4\")();"],
  ["export let v=0;try{await Promise.reject(1);}catch(e){v=e;}"],
  ["async function* f(){yield 1;yield 2;}export let v=0;for await(const x of f())v+=x;"],
  ["function* f(){yield 1;yield 2;}export let v=0;for(const x of f())v=await x;"],
  ["export let v=0;try{v=await 1;}finally{v+=await 2;}"],
  ["export let v=1;{let x=2;v+=await x;}"],
  ["export let v=0; try{throw 1;}catch(e){v=await (e+1);}"],
  ["async function f(){let x=7;return await x;}export default await f();"],
  ["async function f(x){return await(x+1);}export default await f(5);"],
  ["function* g(){let x=1;{let y=2;yield x;yield y;}}export default Array.from(g());"],
  ['function f(x){return x*2;} export const x=await f(21);'],
  ['export const x=await (async()=>42)();'],
  ['export let a=0;await 1;a=await 42;'],
  ['export const a=await Promise.resolve(41).then(x=>x+1);'],
  ['export default this===undefined;'],
  ["const ns=await import(\"d\");export default ns.x;","d","export const x=42;"],
  ["import data from \"d\" with {type:\"json\"};export default data.x;","--json","d","{\"x\":42}"],
  ["const ns=await import(\"d\",{with:{type:\"json\"}});export default ns.default.x;","--json","d","{\"x\":42}"],
  ["export const x=await Promise.resolve(3);"],
  ["import * as ns from \"d\";export default ns===(await import(\"d\"));","d","export let x=1;"],
  ["const ns=await import(\"d\");export default ns.x;","d","export {x} from \"e\";","e","export const x=await 7;"],
  [''],
  ['export const x=1;'],
  ['export default 2+3;'],
  ['export var z=1; export let a=42;'],
  ['let a=3; export {a as renamed};'],
  ['export const p=import.meta===import.meta;'],
  ['export const x=await 42;'],
  ['import {x} from "a";export const y=x+2;', 'a','export const x=40;'],
  ['import {x} from "a";export const y=await (x+2);', 'a','export const x=await 40;'],
  ['import x from "a";export default x(4);','a','export default function(n){return n*n;}'],
  ['import * as ns from "a"; export const entries=Object.keys(ns);','a','export const z=1,a=2;'],
  ['import {x,inc} from "a";inc();export {x};','a','export let x=0;export function inc(){x++;}'],
  ['export * from "a";export * from "b";','a','export const x=1,y=2;','b','export const x=3,z=4;'],
  ['export * as ns from "a";','a','export const x=2;'],
  ['export {x as z} from "a";','a','export {x} from "b";','b','export const x=7;'],
  ['export * from "a";export const x=2;','a','export * from "main";export const y=3;'],
  ['import {f} from "a"; export function g(){return 6;} export const x=f();',
    'a','import {g} from "main"; export function f(){return g()+1;}'],
  ['import "a";import "b";export const n=globalThis.count;',
    'a','import "c";','b','import "c";','c','globalThis.count=(globalThis.count??0)+1;'],
  ['import {a} from "a";import {b} from "b";export const n=a+b;',
    'a','export const a=await Promise.resolve(12);','b','export const b=await 30;']
]
for (const graph of suites) {
  const context = vm.createContext({})
  const modules = new Map()
  const link = specifier => modules.get(specifier)
  const importModuleDynamically = async specifier => {
    const m = link(specifier)
    if (m.status === 'unlinked') await m.link(link)
    if (m.status === 'linked') await m.evaluate({timeout:2000})
    return m
  }
  const source = (name,body) => new vm.SourceTextModule(body,
    {identifier:name,context,importModuleDynamically})
  modules.set('main',source('main',graph[0]))
  for (let i=1;i<graph.length;) {
    const json = graph[i]==='--json'
    if (json) ++i
    const name=graph[i++],body=graph[i++]
    if (json) modules.set(name,new vm.SyntheticModule(['default'],function(){
      this.setExport('default',JSON.parse(body))
    },{identifier:name,context}))
    else modules.set(name,source(name,body))
  }
  const root = modules.get('main')
  await root.link(link)
  await root.evaluate({timeout:2000})
  const expected = JSON.stringify(root.namespace)
  if (graph.some(source=>/[\t\r\n]/.test(source))) throw Error('invalid module vector')
  process.stdout.write([expected,...graph].join('\t')+'\n')
}
