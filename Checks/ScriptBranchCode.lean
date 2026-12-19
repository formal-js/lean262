import Checks.ScriptBranchSyntax
import Ecma262.Runtime.Tail.Resources.ScriptBranchCode

namespace Checks.ScriptBranch
open Ecma262 Grammar Runtime Runtime.Tail.Resources
open Runtime.Tail.Resources.ScriptBranch
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def arrow : OrdinaryFunctionSyntax :=
  let path := declarationSite ++ [1,0,1,1,0]
  let n := (Runtime.AnnexC.occurrence refined.val path).getD refined.val
  ⟨Grammar.sourceText n.span,n.children[0]?.getD n,n.children[2]?.getD n,
    true,false,path.reverse,{}⟩

theorem code (r : Realm) (off : r.browser = false) :
    SourceProgram r sourceText refined.val arrow := by
  refine ⟨?_,?_,?_⟩
  · rw [show sourceFeatures r {} = {} by simp [sourceFeatures,off]]
    exact accepted
  · have simple (a : Realm) : let b := {a with browser := false}
        ScriptSyntax.translatedScript b {} {annexB := b.browser} refined.val =
        .ok (program arrow) := by rfl
    have same : {r with browser := false} = r := by rw [←off]
    exact same ▸ (simple r : ScriptSyntax.translatedScript {r with browser := false} {}
      {annexB := false} refined.val = .ok (program arrow))
  · intro i h
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    have check (b : Bool) : let a := {r with browser := b}
        compileFunction a (function a arrow i h) {} = .ok (Branch.code (Branch.body a)) := by
      cases b <;> rfl
    exact check r.browser

end Checks.ScriptBranch
