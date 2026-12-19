import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.SwitchLabels
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "switch(x){case 1:label:{if(y)break label;break;}}" == some true
#guard script "switch(x){case 1:with(o){if(y)break;z();}}" == some true
#guard script "function f(){switch(x){default:with(o)try{break;}finally{g();}}}" == some true
#guard mod "switch(x){case 1:a:b:{if(y)break a;else break;}}" == some true
#guard script "while(x)switch(y){case 2:a:with(o){if(z)continue;break;}}" == some true
#guard script "switch(x){case 1:l:with(o)continue;}" == none
#guard mod "switch(x){case 1:with(o)break;}" == none

end Checks.SwitchLabels
