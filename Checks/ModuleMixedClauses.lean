import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
import Ecma262.Runtime.SourceTest

namespace Checks.ModuleMixedClauses
open Ecma262 Grammar Runtime ModuleCoverage SourceCode ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {r : Realm} {opts : Options} {src : Source} {n : Node}

def covers (tree : Node) :=
  Operands.covers tree && (ModuleBody.items tree).all Mixed.Exceptions.Clauses.supported

theorem support (ok : Accepted .module (sourceFeatures r opts) src n) (pass : covers n = true) :
    localSupport r opts n := by
  obtain ⟨operands,all⟩ := Bool.and_eq_true_iff.mp pass
  have supply := Operands.supply ok operands
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact Mixed.Exceptions.Clauses.ready ok doc member supply (List.all_eq_true.mp all _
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

/- A switch absorbs break while only an enclosing loop can absorb continue. -/
#guard read "while(x)switch(y){case 0:continue;}" == some true
#guard read "switch(x){case 0:if(a)break;}" == some true
#guard read "switch(x){case 0:for(;;)continue;}" == some true
#guard read "switch(x){case 0:continue;}" == none
#guard read "for(;;)switch(x){default:try{continue;}finally{break;}}" == some true
#guard read "a:while(x)switch(y){default:continue a;}" == some true
#guard read "switch(x){case 0:switch(y){default:break;}break;}" == some true
#guard read "switch(x){default:try{f();}catch(e){if(e)break;}}" == some true

/- All case selectors surround a single lexical scope, including the
default clause. A nested block has its own lexical and disposal scope. -/
#guard read "switch(x){case 0:let y;default:if(x)y=1;case 1:var z;}" == some true
#guard read "switch(x){case 0:let y;default:let y;}" == none
#guard read "switch(x){case 0:let y;default:case 1:if(x)var y;}" == none
#guard read "switch(x){case 0:{let y;}default:let y;}" == some true
#guard read "switch(x){case 0:using y=f();}" == none
#guard read "switch(x){case 0:{using y=f();break;}}" == some true
#guard read "{let y;switch(x){case 0:try{var y;}finally{}}}" == none

end Checks.ModuleMixedClauses
