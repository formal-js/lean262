import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.BlockDuplicates
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

private def twice := "{function f(){}function f(){}}"

#guard script twice web == some true
#guard script twice == none
#guard mod twice == none
#guard script ("'use strict';" ++ twice) web == none
#guard script ("function outer(){" ++ twice ++ "}") web == some true
#guard script ("function outer(){'use strict';" ++ twice ++ "}") web == none
#guard script "switch(x){case 1:function f(){}default:function f(){}}" web == some true
#guard script "switch(x){case 1:function f(){}default:function* f(){}}" web == none
#guard script "switch(x){case 1:{function f(){}function f(){}break;}}" web == some true
#guard script "{function f(){}function f(){}var f;}" web == none
#guard script "{async function f(){}function f(){}}" web == none
#guard script "{function f(){}class f{}}" web == none

end Checks.BlockDuplicates
