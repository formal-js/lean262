import Checks.FragmentInput

namespace Checks.FragmentSource
open Ecma262 Grammar Runtime StatementAudit.Fragment

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

#guard read "if(a)if(b)c();else throw x;" == some true
#guard read "let x=[,1,...y]; x?.f(...x);" == some true
#guard read "var a={x:1,[y]:2,...z};" == some true
#guard read "{debugger;{f();throw this;}}" == some true
#guard read "while(x)break; do continue;while(y);" == some true
#guard read "with(x)y=z;" true == some true
#guard read "const s=`a${1+2}b`\ns" == some true
#guard read "class C {;;} new C();" == some true
#guard read "([a,,...b]=c);" == some true
#guard read "({[x]:y=3,...z}=source);" == some true
#guard read "let C=class extends B {;;};" == some true
#guard read "function f(a,...args){} f(0);" == some true
#guard read "async function* g(){}" == some true
#guard read "label: function f(){}" true == some true
#guard read "const f=(x,y)=>x+y; f(1,2);" == some true
#guard read "let f=x=>y=>x*y;" == some true

end Checks.FragmentSource
