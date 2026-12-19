import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.SourceParameters
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

inductive Goal where | script | module

def read (entry : Goal) (input : String) :=
  let src := input.toList.map fun c => (⟨c.val.toNat, by have := c.valid; omega⟩ : CodePoint)
  match entry with
  | .script => StatementAudit.Fragment.checkSource {} src
  | .module => ModuleCoverage.Fragment.checkSource {} src

#guard read .script "const f=({x=2},...r)=>x+r.length;" == some true
#guard read .script "function f(x=()=>42){return x();}" == some true
#guard read .script "let f=function*([a=1]){return a;};" == some true
#guard read .script "let o={set x({y}){},m(a=1){return a;}};" == some true
#guard read .script "class C{static{x();}m([x]){return x;}}" == some true
#guard read .script "class C{static {var x;}}" == some true
#guard read .script "function f(x=1){'use strict';}" == none
#guard read .script "function f(a,a=1){}" == none
#guard read .module "export default function([x=1]){return x;}" == some true
#guard read .module "export const f=async({x})=>await x;" == some true
#guard read .module "export class C{static{this.x=2;}f(x=1){return x;}}" == some true
#guard read .module "{using x=f(); {const y=()=>x; y();}}" == some true
#guard read .module "export default (x=await y)=>x;" == none

end Checks.SourceParameters
