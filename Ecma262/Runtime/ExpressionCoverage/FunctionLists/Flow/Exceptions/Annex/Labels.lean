module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex.Checks
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Labels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
open Grammar
open Jumps (Safe)

variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {x : Node} {allow : Bool} {l : Labels.Context}

private theorem simpleSafe (yes : simple dup x = true)
    (ih : ∀ y ∈ armLists x, Safe allow y) : Safe allow x := by
  unfold simple at yes
  split at yes
  · intro q l active
    change (false || (false || (false || (false ||
      (Labels.inspect q _ (Labels.clearPending q l) || false))))) = false
    rw [Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.blockSafe (Bool.and_eq_true_iff.mp yes).1 ih q _ (Ecma262.Grammar.Labels.clearPending_inIteration q active)]
    rfl
  · contradiction

theorem safe (yes : testWith dup x = true) (ih : ∀ y ∈ lists x, Safe allow y) : Safe allow x := by
  rcases Bool.or_eq_true_iff.mp yes with normal|added
  · exact Exceptions.safe normal ih
  unfold extra at added
  split at added
  · obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp added
    intro q l active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z || false))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    rw [Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.blockSafe b (fun _ m => ih _ (List.mem_append_left _ m)) q z h,
      simpleSafe c (fun _ m => ih _ (List.mem_append_right _ m)) q z h]
    rfl
  · obtain ⟨bc,f⟩ := Bool.and_eq_true_iff.mp added
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp bc
    intro q l active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z ||
      (Labels.inspect q _ z || false)))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    rw [Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.blockSafe b (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_left _ m))) q z h,
      simpleSafe c (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_right _ m))) q z h,
      Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.finallySafe f (fun _ m => ih _ (List.mem_append_right _ m)) q z h]
    rfl
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
