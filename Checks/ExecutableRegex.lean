import Ecma262.Runtime.Descriptor
import Ecma262.RegExp.Executable
import Ecma262.Runtime.Runner.Base
import Checks.RegExpStatic

namespace Checks.ExecutableRegex
open Ecma262 Ecma262.Runtime Ecma262.RegExp

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def group : Slots := ⟨lit "()",JSString.empty,Grammar.root RegExpStatic.parsed,false⟩

def result (slots : Slots) (s : JSString) (i : Nat) :=
  (Executable.run slots s i).map Subtype.val

theorem exact_result (ok : result slots s i = some value) :
    matchAt slots s i = some value := by
  unfold result at ok
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact a.property

theorem empty_group :
    matchAt group (lit "a") 1 = some (some ⟨1,[some ⟨1,1⟩]⟩) := by
  apply exact_result
  rfl

theorem past_end : result group (lit "a") 2 = none := by rfl

theorem run_empty_group (δ : Dispatch) (h : Heap) :
    Executes δ h (.matchPattern group (lit "a") 1) h (.ok (some ⟨1,[some ⟨1,1⟩]⟩)) :=
  .matchPattern empty_group

end Checks.ExecutableRegex
