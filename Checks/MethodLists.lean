import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.MethodLists
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (input : String) := StatementAudit.Fragment.checkSource {} (source input)
private def mod (input : String) := ModuleCoverage.Fragment.checkSource {} (source input)

#guard script "let o={m(a){var b=a;return b;}};" == some true
#guard script "({get x(){let v=this.y;return v;},set x([v]){const w=v;this.y=w;}});" == some true
#guard script "let o={*[k](a){'use strict';let u=a;yield u;}};" == some true
#guard script "class C{static{using v=f();this.v=v.x;}m(){using r=g();return r.x;}}" == some true
#guard script "class C{#x;get v(){const a=this.#x;return a;}}" == some true
#guard mod "export class C{async *m(){await using x=await f();yield x;}}" == some true
#guard mod "export default {async f({a}){let [b]=a;return await b;}};" == some true
#guard script "({m(a){const a=0;}});" == none
#guard script "({set x(v){'use strict';let eval=v;}});" == none
#guard mod "class C{get x(){let y;var y;}}" == none

end Checks.MethodLists
