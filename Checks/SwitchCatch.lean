import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.SwitchCatch
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "switch(x){case 1:try{f();}catch(e){var e;break;}}" web == some true
#guard script "switch(x){case 1:try{f();}catch(e){var e;break;}}" == none
#guard script "switch(x){case 1:try{f();}catch({e}){var e;break;}}" web == none
#guard script "switch(x){case 1:try{f();}catch(e){let e;break;}}" web == none
#guard script "function f(){switch(x){default:try{}catch(e){var e;if(e)break;}finally{g();}}}" web == some true
#guard script "switch(x){default:try{}catch(e){var e;continue;}}" web == none
#guard mod "switch(x){case 1:try{}catch(e){var e;break;}}" == some true

end Checks.SwitchCatch
