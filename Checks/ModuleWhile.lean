import Ecma262.Runtime.ModuleCoverage.While
import Ecma262.Runtime.SourceTest

namespace Checks.ModuleWhile
open Ecma262 Grammar Runtime ModuleCoverage SourceCode ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {r : Realm} {opts : Options} {src : Source} {n : Node}

def covers (tree : Node) :=
  Operands.covers tree && (ModuleBody.items tree).all While.supported

theorem support (ok : Accepted .module (sourceFeatures r opts) src n) (pass : covers n = true) :
    localSupport r opts n := by
  obtain ⟨operands,all⟩ := Bool.and_eq_true_iff.mp pass
  have supply := Operands.supply ok operands
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact While.ready ok doc member supply (List.all_eq_true.mp all _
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

#guard read "while(false);" == some true
#guard read "do{}while(false)" == some true
#guard read "do{break;}while(true)while(false);" == some true
#guard read "while(x)continue;" == some true
#guard read "while(x)if(y)break;else continue;" == some true
#guard read "outer:inner:do continue outer;while(false);" == some true
#guard read "outer:while(x){if(y)break outer;continue;}" == some true
#guard read "loop:while(x){do{continue loop;}while(y);break;}" == some true
#guard read "while(await f()){await g();break;}" == some true
#guard read "while(x){let a;var b;var b;if(y)continue;break;}" == some true
#guard read "while(x){using resource=f();break;}" == some true
#guard read "do{await using r=f();continue;}while(a);" == some true
#guard read "while(x){let a;var a;}" == none
#guard read "while(x)break missing;" == none
#guard read "a:while(x){b:{continue b;}}" == none
#guard read "a:a:while(x);" == none
#guard read "while(x)with(y);" == none
#guard read "while(x)function f(){}" == none
#guard read "while(x){try{}finally{}}" == some false

end Checks.ModuleWhile
