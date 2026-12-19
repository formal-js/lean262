import Ecma262.Runtime.SourceTest

namespace Checks.FlowWebRejection
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

/-- SourceTest.check_none depends only on acceptance, so the negative
cases do not need to import the statement compiler. -/
def browser : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

def source (s : String) : Source := s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩

def rejected (s : String) (features : SourceCode.Features := {}) :=
  match SourceTest.read .script features (source s) 200000 with
  | .yes _ _ => false
  | .no _ => true

theorem rejected_iff (s : String) (features : SourceCode.Features) :
    rejected s features = true ↔ ∀ n, ¬SourceCode.Accepted .script features (source s) n := by
  unfold rejected
  cases SourceTest.read .script features (source s) 200000 with
  | yes n ok => exact ⟨by simp, fun bad => (bad n ok).elim⟩
  | no bad => exact ⟨fun _ => bad,fun _ => rfl⟩

#guard rejected "'use strict';while(x)with(o)break;" browser
#guard rejected "if(x){for(var a=1 in o){if(a)break;}}"
#guard rejected "'use strict';if(x){for(var a=1 in o);}" browser
#guard rejected "while(x){try{g();}catch(e){var e;break;}}" {annexB := true}
#guard rejected "with(o)continue;" browser
#guard rejected "if(x){try{}catch({e}){var e;}}" browser

end Checks.FlowWebRejection
