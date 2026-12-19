import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.ModuleFragment
open Ecma262 Grammar Runtime ModuleCoverage.Fragment

def read (input : String) :=
  checkSource {} (input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)

#guard read "" == some true
#guard read "import 'm';export const x=1;" == some true
#guard read "export var a,b=3;export {b as c};" == some true
#guard read "export let [a,,...r]=xs;" == some true
#guard read "const {x:y=1}=o;export default y;" == some true
#guard read "using file=open(); file.read();" == some true
#guard read "await using x=await f();" == some true
#guard read "var q=0; q++; export {q};" == some true
#guard read "export default await p;" == some true
#guard read "export default 1;export default 2;" == none
#guard read "export {missing};" == none
#guard read "let x; var x;" == none
#guard read "export function f(){return 1;}" == some true
#guard read "export default x=>x+1;" == some true
#guard read "const f=function(x){return x*2;};export default f;" == some true
#guard read "var o={get x(){return 1;}};o.x;" == some true
#guard read "export const {a:f=()=>1}=o;" == some true
#guard read "export default async function*(){return 7;}" == some true
#guard read "export class C{#x=1;get x(){return this.#x;}}" == some true
#guard read "export default class {static y=()=>2;}" == some true
#guard read "let x=class{m(){return 1;}};new x().m();" == some true
#guard read "export function f(){let x=1;return x;}" == some true
#guard read "export function f(a,a){}" == none

#guard read "if (x) if(y) var a=()=>1; else throw Error();" == some true

end Checks.ModuleFragment
