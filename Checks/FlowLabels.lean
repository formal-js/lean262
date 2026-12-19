import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.FlowLabels
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)


#guard script "a:b:while(x){if(y)continue a;else break b;}" == some true
#guard script "a:{let x=1;try{if(x)break a;}finally{f();}var y;}" == some true
#guard script "function f(){l:for(let i=0;i<3;i++){if(i)continue l;break l;}}" == some true
#guard script "let f=()=>{A:do{if(y)break A;}while(x);};" == some true
#guard script "class C{static{x:{if(y)break x;}}}" == some true
#guard script "a:with(o){if(x)break a;}" web == some true
#guard mod "outer:for await(const x of xs){try{if(x)continue outer;}finally{f();}}" == some true
#guard script "l:while(x){l:if(y)break l;}" == none
#guard script "l:{if(y)continue l;}" == none
#guard script "l:while(x){let f=()=>{break l;};}" == none
#guard mod "a:while(x){if(y)break b;}" == none

end Checks.FlowLabels
