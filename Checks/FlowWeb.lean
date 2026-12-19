import Ecma262.Runtime.StatementAudit.FragmentSource

namespace Checks.FlowWeb
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

def browser : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

def read (s : String) (features : SourceCode.Features := {}) :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩
  StatementAudit.Fragment.checkSource features src

#guard read "while(x){with(o){if(y)break;}}" == some true
#guard read "if(x)with(o)for(var k in a)if(k)continue;" == some true
#guard read "for(;;)with(o)try{break;}finally{f();}" == some true
#guard read "if(x){for(var a=1 in o){if(a)break;}}" browser == some true
#guard read "while(x){try{g();}catch(e){var e;break;}}" {catchVariables := true} == some true
#guard read "with(o)try{}catch(e){for(var e=1 in a)continue;}" browser == some true

end Checks.FlowWeb
