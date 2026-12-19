import Ecma262.Runtime.ModuleCoverage.For
import Ecma262.Runtime.SourceTest

namespace Checks.ModuleFor
open Ecma262 Grammar Runtime ModuleCoverage SourceCode ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 3800000

variable {r : Realm} {opts : Options} {src : Source} {n : Node}

def covers (tree : Node) :=
  Operands.covers tree && (ModuleBody.items tree).all For.supported

theorem support (ok : Accepted .module (sourceFeatures r opts) src n) (pass : covers n = true) :
    localSupport r opts n := by
  obtain ⟨expr,items⟩ := Bool.and_eq_true_iff.mp pass
  have supply := Operands.supply ok expr
  intro xs doc a i member
  have mem : a ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact For.ready ok doc member supply (List.all_eq_true.mp items _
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

-- Classic loops with the four possible initializer forms.
#guard read "for (;;) break;" == some true
#guard read "for (x=0;x<2;x++) continue;" == some true
#guard read "for (var x=0,y=2;x<y;++x) var z=x;" == some true
#guard read "for (let [a,b]=pair;a<b;a++) {const c=a;f(c);}" == some true

-- Each of in, of and await-of can receive a reference, an assignment
-- pattern, a var binding, or a lexical binding.
#guard read "for (obj.k in xs) ; for ({x} in ys) ;" == some true
#guard read "for (var k in xs) {var copy=k;} for (const [x] in ys) f(x);" == some true
#guard read "for (obj.k of xs) ; for ([x,...a] of ys) x++;" == some true
#guard read "for (var {k} of xs) ; for (const x of ys) use(x);" == some true
#guard read "for await (obj.k of xs) ; for await ({x} of ys) ;" == some true
#guard read "for await (var k of xs) ; for await (const [a,b] of ys) await f(a,b);" == some true
#guard read "for (using x of xs) ; for await (await using y of ys) {}" == some true

-- Nested control flow with labels and multiple levels of iteration.
#guard read "for (;;) if(x) break;" == some true
#guard read "outer: for (let i=0; i<n; ++i) for (const x of xs) if (x) continue outer;" == some true
#guard read "a:b:for await (const v of xs) {if (v) break a; else continue b;}" == some true
#guard read "for (const k in obj) while (obj[k]) {var x=k; break;}" == some true
#guard read "for (const x of xs) {using y=f(x); if(y) continue; g(y);}" == some true

-- Static errors and a valid body outside the supported fragment.
#guard read "for (var x=1 in xs) ;" == none
#guard read "for (let [x,x] of xs) ;" == none
#guard read "for (const x of xs) {var x;}" == none
#guard read "for (let x=0;;) var x;" == none
#guard read "for await (x in xs) ;" == none
#guard read "for (var x=1 in xs) ;" {annexB := true} == none
#guard read "for (;;) break missing;" == none
#guard read "for (let x=0;;) for (var x of xs) ;" == none
#guard read "for (;;) switch(x){}" == some false

end Checks.ModuleFor
