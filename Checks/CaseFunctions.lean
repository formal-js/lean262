import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.CaseFunctions
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "switch(x){case 0:if(x)function g(){}}" web == some true
#guard script "switch(x){default:if(x)function g(){}else break;}" web == some true
#guard script "switch(x){default:if(x)break;else function g(){}}" web == some true
#guard script "switch(x){case 1:if(x)function g(){}else function f(){}}" web == some true
#guard script "switch(x){default:{if(x)function g(){}else break;}}" web == some true
#guard script "while(a)switch(x){default:if(x)continue;else function f(){}}" web == some true
#guard script "function h(){switch(x){default:if(x)function f(){}else return 1;}}" web == some true
#guard script "switch(x){default:if(x)function f(){}else continue;}" web == none
#guard mod "switch(x){default:if(x)function f(){}else break;}" == none

end Checks.CaseFunctions
