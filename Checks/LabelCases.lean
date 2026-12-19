import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.LabelCases
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)

#guard script "switch(x){case 1:a:function f(){}break;}" web == some true
#guard script "switch(x){case 1:a:b:function f(){}break;}" web == some true
#guard script "switch(x){case 1:{a:function f(){}break;}}" web == some true
#guard script "function g(){switch(x){default:{a:b:function f(){}break;}}}" web == some true
#guard script "switch(x){case 1:a:function f(){}case 2:let f;}" web == none
#guard script "switch(x){case 1:a:b:function f(){}case 2:let f;}" web == some true
#guard script "switch(x){case 1:a:function f(){}continue;}" web == none

end Checks.LabelCases
