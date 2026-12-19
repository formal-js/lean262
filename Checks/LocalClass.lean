import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.LocalClass
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "function f(){class C{}return new C();}" == some true
#guard script "function f(x){class C{m(){return x;}}return new C().m();}" == some true
#guard script "let f=()=>{class C{#x=1;get x(){return this.#x;}}return new C().x;};" == some true
#guard script "function f(){class C{static{function g(){return 1;}this.x=g();}}return C.x;}" == some true
#guard script "function f(){class C{m(){class D{}return D;}}return C;}" == some true
#guard script "function f(){class C extends B{m(){return super.m();}}return C;}" == some true
#guard mod "export function f(){class C{async *g(x){yield await x;}}return C;}" == some true
#guard script "function f(){class C{}var C;}" == none
#guard script "function f(){class C{m(){with(o)return p;}}}" web == none
#guard script "function f(){class C{static{return 1;}}}" == none

end Checks.LocalClass
