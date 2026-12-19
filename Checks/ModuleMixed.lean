import Ecma262.Runtime.ModuleCoverage.Mixed
import Ecma262.Runtime.SourceTest

namespace Checks.ModuleMixed
open Ecma262 Grammar Runtime ModuleCoverage SourceCode ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {r : Realm} {opts : Options} {src : Source} {n : Node}

def covers (tree : Node) :=
  Operands.covers tree && (ModuleBody.items tree).all Mixed.supported

theorem support (ok : Accepted .module (sourceFeatures r opts) src n) (pass : covers n = true) :
    localSupport r opts n := by
  obtain ⟨operands,all⟩ := Bool.and_eq_true_iff.mp pass
  have supply := Operands.supply ok operands
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact Mixed.ready ok doc member supply (List.all_eq_true.mp all _
    (doc.items.symm ▸ List.mem_map_of_mem mem))

theorem source_result {budget : Nat}
    (yes : SourceTest.checkTree .module covers (sourceFeatures r opts) src budget = some true) :
    ∃ n code, Accepted .module (sourceFeatures r opts) src n ∧ ModuleBody.compile r n opts = .ok code := by
  obtain ⟨tree,ok,pass⟩ := SourceTest.check_some.mp yes
  obtain ⟨code,done⟩ := translation ok (support ok pass)
  exact ⟨tree,code,ok,done⟩

def read (s : String) :=
  SourceTest.checkTree .module covers {}
    (s.toList.map fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩)

#guard read "a:{break a;}" == some true
#guard read "if(x){let a;f(a);}else do{}while(x);" == some true
#guard read "label:if(x)break label;else var a;" == some true
#guard read "{outer:while(a){if(b)break outer;}var x;}" == some true
#guard read "{for(;;){do{break;}while(x);break;}}" == some true
#guard read "while(x){for(let k of xs){if(k)continue;}}" == some true
#guard read "if(x)for await(const y of ys)f(y);" == some true
#guard read "a:{using r=f();if(x)break a;}" == some true
#guard read "{let y;if(x)var y;}" == none
#guard read "{if(x)continue;}" == none
#guard read "a:if(x)continue a;" == none
#guard read "a:{break;}" == none
#guard read "{class X{}}" == some false

end Checks.ModuleMixed
