import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.LoopLabel
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "for(var x=0 in y)a:function f(){}" web == some true
#guard script "function g(){for(var x=0 in y)a:b:function f(){return 1;}}" web == some true
#guard script "{let f;for(var x=0 in y)a:function f(){}}" web == some true
#guard script "for(var x in y)a:function f(){}" web == none
#guard script "for(x of y)a:function f(){}" web == none
#guard script "for(var x=0;;)a:function f(){}" web == none
#guard script "'use strict';for(var x=0 in y)a:function f(){}" web == none
#guard mod "for(var x=0 in y)a:function f(){}" == none
end Checks.LoopLabel
