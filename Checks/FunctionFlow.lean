import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.FunctionFlow
open Ecma262 Grammar Runtime
set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def text (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (input : String) := StatementAudit.Fragment.checkSource {} (text input)
private def mod (input : String) := ModuleCoverage.Fragment.checkSource {} (text input)

#guard script "function f(a){if(a){var x=1;}else{var y=2;}return x||y;}" == some true
#guard script "function f(x){while(x){if(--x)continue;break;}return x;}" == some true
#guard script "let f=x=>{do{let y=x--;if(y){continue;}else break;}while(x);return x;};" == some true
#guard script "({m(a){if(a){using r=g();return h(r);}return 0;}});" == some true
#guard script "class C{static{while(x){{if(y)break;else x--;}}}}" == some true
#guard mod "export function f(a){'use strict';if(a){let x=1;return g(x);}}" == some true
#guard mod "export default async function(){while(x){await using r=open();if(r)break;}}" == some true
#guard mod "for(;;){try{break;}finally{f();}}export default 1;" == some true
#guard script "function f(a){if(a){var p;}else{var q;}let p;}" == none
#guard script "function f(a){while(a){if(a){continue;}}break;}" == none
#guard mod "function f(a){while(a){{let x;if(a)var x;}}}" == none
#guard mod "function f(){while(x){let g=()=>{break;};}}" == none
#guard script "var a=1;if(a){var b=2;}else{var c=3;}b;" == some true
#guard script "let i=3;while(i){if(--i)continue;break;}" == some true
#guard script "do{using r=get();if(r)break;}while(x);" == some true
#guard script "while(x){{let y;if(x)var y;}}" == none

end Checks.FunctionFlow
