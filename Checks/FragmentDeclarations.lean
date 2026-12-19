import Checks.FragmentInput

namespace Checks.FragmentSource
open Ecma262 Grammar Runtime StatementAudit.Fragment

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

#guard read "let [a,,...b]=xs, {c:d=3}=o;" == some true
#guard read "if(f()) xs.map(x=>x+1);" == some true
#guard read "let a=async(x)=>await x;" == some true
#guard read "var g=function* h(a,...b){};" == some true
#guard read "class B extends A {;;}" == some true
#guard read "const f=()=>{return 1;};" == some true
#guard read "function f(x){return x+1;} f(2);" == some true
#guard read "const g=function(x){return y=>x*y;};" == some true
#guard read "function f(x){x++;return x;}" == some true
#guard read "try {} finally {}" == some true
#guard read "try {throw [1];} catch([e]) {e;} finally {f();}" == some true
#guard read "switch(x){case 1: f();break;default: throw x;}" == some true
#guard read "if(x){f(x);}else if(y){{throw y;}}" == some true
#guard read "if(x) function f(a,...r){}" true == some true
#guard read "if(x) function f(a,...r){}" == none
#guard read "let C=class extends B { #a=2; static [k]=f(); };" == some true

end Checks.FragmentSource
