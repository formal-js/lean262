import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.ArmDuplicates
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


#guard script ("try" ++ twice ++ "finally{}") web == some true
#guard script ("try{}finally" ++ twice) web == some true
#guard script ("try{}catch" ++ twice) web == some true
#guard script ("try{}catch(e)" ++ twice) web == some true
#guard script "try{}catch(e){var e;function f(){}function f(){}}" web == some true
#guard script ("switch(x){default:try" ++ twice ++ "finally{break;}}") web == some true
#guard script ("try{}catch(f)" ++ twice) web == none
#guard mod ("try{}finally" ++ twice) == none
#guard script ("try" ++ twice ++ "finally{}") == none

end Checks.ArmDuplicates
