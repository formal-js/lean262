import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.FunctionNested
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "function f(x){function g(y){return x+y;}return g(1);}" == some true
#guard script "function f(){function g(){function h(){return 1;}return h();}return g();}" == some true
#guard script "let f=()=>{function g({x},y=1){return x+y;}return g({x:2});};" == some true
#guard script "({m(){function* g(){yield 1;}return g();}});" == some true
#guard script "function f(){function g(){'use strict';return h();}return g();}" == some true
#guard script "class C{static{function g(){return 1;}this.x=g();}}" == some true
#guard script "(function(){function g(){with(o)return x;}return g();});" == some true
#guard mod "export function f(){async function* g(){yield await h();}return g();}" == some true
#guard script "function f(){let g;function g(){}}" == none
#guard script "function f(){'use strict';function g(){with(o)g();}}" == none
#guard script "function f(){function g(a=0){'use strict';return a;}}" == none
#guard mod "export function f(){function g(eval){}}" == none

end Checks.FunctionNested
