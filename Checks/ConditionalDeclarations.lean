import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.ConditionalDeclarations
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "if(x)function f(a=1){class C{}return a;}" web == some true
#guard script "while(y){if(x)function f(){}else break;}" web == some true
#guard script "while(y){if(x)continue;else function f(){return 1;}}" web == some true
#guard script "function g(){if(x)function a(){}else function b(){}return a;}" web == some true
#guard script "function g(){if(x)function a(){if(y)function b(){}}}" web == some true
#guard script "if(x)function f(){'use strict';return 1;}else function f(){}" web == some true
#guard script "function g(){'use strict';if(x)function f(){}}" web == none
#guard script "if(x)function f(a=1){'use strict';}" web == none
#guard mod "if(x)function f(){}" == none

end Checks.ConditionalDeclarations
