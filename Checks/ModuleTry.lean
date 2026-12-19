import Ecma262.Runtime.ModuleCoverage.Try
import Ecma262.Runtime.SourceTest

namespace Checks.ModuleTry
open Ecma262 Grammar Runtime ModuleCoverage SourceCode ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 3800000

variable {r : Realm} {opts : Options} {src : Source} {n : Node}

def covers (tree : Node) :=
  Operands.covers tree && (ModuleBody.items tree).all Try.supported

theorem support (ok : Accepted .module (sourceFeatures r opts) src n) (pass : covers n = true) :
    localSupport r opts n := by
  obtain ⟨expr,items⟩ := Bool.and_eq_true_iff.mp pass
  have supply := Operands.supply ok expr
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact Try.ready ok doc member supply (List.all_eq_true.mp items _
    (doc.items.symm ▸ List.mem_map_of_mem mem))

theorem source_result {budget : Nat}
    (yes : SourceTest.checkTree .module covers (sourceFeatures r opts) src budget = some true) :
    ∃ n code, Accepted .module (sourceFeatures r opts) src n ∧ ModuleBody.compile r n opts = .ok code := by
  obtain ⟨tree,ok,pass⟩ := SourceTest.check_some.mp yes
  obtain ⟨code,translated⟩ := translation ok (support ok pass)
  exact ⟨tree,code,ok,translated⟩

def read (input : String) (features : Features := {}) :=
  SourceTest.checkTree .module covers features
    (input.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩)

#guard read "try{}catch{}" == some true
#guard read "try{}finally{}" == some true
#guard read "try{await f();}catch([a,...r]){}finally{}" == some true
#guard read "try{}catch({[g()]:[h=1]}){}" == some true
#guard read "try{}catch(e){let e;}" == none
#guard read "try{}catch([e,e]){}" == none
#guard read "try{}catch(e){var e;}" == none
#guard read "try{}catch(e){var e;}" {catchVariables := true} == some true
#guard read "try{}catch([e]){var e;}" {catchVariables := true} == none

end Checks.ModuleTry
