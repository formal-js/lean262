import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.LabelDeclarations
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "a: function f(x=1){class C{}return x;}" web == some true
#guard script "a:b:c:function f(){if(x)function g(){}}" web == some true
#guard script "function g(){l:function f(){return 1;}return f;}" web == some true
#guard script "function g(){a:b:function f(){class C{}return C;}}" web == some true
#guard script "{l:function f(){return 2;}}" web == some true
#guard script "{a:b:function f(){return 3;}}" web == some true
#guard script "while(x){a:b:function f(){}break;}" web == some true
#guard script "a:a:function f(){}" web == none
#guard script "if(x)a:function f(){}" web == none
#guard script "function g(){'use strict';a:function f(){}}" web == none
#guard script "a:function f(){}" == none
#guard mod "a:function f(){}" == none

end Checks.LabelDeclarations
