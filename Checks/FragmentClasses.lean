import Checks.FragmentInput

namespace Checks.FragmentSource
open Ecma262 Grammar Runtime StatementAudit.Fragment

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

#guard read "if(b){let [x]=y; x;}else{var z=1;}" == some true
#guard read "try {let a=0;}catch({x}){var y=x;}" == some true
#guard read "for(let i=0;i<3;i++) f(i);" == some true
#guard read "for(const [x] of xs) f(x);" == some true
#guard read "a:b:break a;" == some true
#guard read "a:b:break c;" == none
#guard read "let o={g(){},set x(v){},get x(){}};" == some true
#guard read "class C extends B { #x=1; static key=2; }" == some true
#guard read "class C { f(){} }" == some true
#guard read "class C { #x=1; get x(){return this.#x;} }" == some true
#guard read "let C=class { m(x){return x*x;} };" == some true
#guard read "let o={m(x){return x;}};" == some true
#guard read "a:function f(){return 1;}" true == some true
#guard read "class C { static { f(); } }" == some true
#guard read "break;" == none
#guard read "let x; let x;" == none
#guard read "class C { m(){return x=>x;} }" == some true
#guard read "const C=class { f=function*(){return 1;}; };" == some true
#guard read "let o={C:class {m(){return {get x(){return 1;}};}}};" == some true
#guard read "class C { f=eval=>eval; }" == none
#guard read "class C { f=function(a,a){}; }" == none

end Checks.FragmentSource
