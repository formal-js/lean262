import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.SwitchDeclarations
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "switch(x){case 0:function f(){return 1;}break;default:f();}" == some true
#guard script "switch(x){case 1:class C{}break;case 2:new C();}" == some true
#guard script "switch(x){case 1:if(y){function f(){}break;}}" == some true
#guard script "function f(){switch(x){default:async function* g(){yield 1;}return g();}}" == some true
#guard script "switch(x){case 1:{class C{}break;}default:class C{}}" == some true
#guard mod "switch(x){case 0:function f(){return 1;}default:f();}" == some true
#guard script "switch(x){case 1:class C{}break;default:class C{}}" == none
#guard script "switch(x){case 1:function f(){}break;default:let f;}" == none
#guard script "switch(x){default:using r=o;}" == none

end Checks.SwitchDeclarations
