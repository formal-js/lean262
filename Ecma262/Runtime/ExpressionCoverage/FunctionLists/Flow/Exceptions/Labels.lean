module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
open Grammar Jumps

variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {x : Node} {allow : Bool} {l : Labels.Context}

theorem blockSafe (yes : blockTest dup x = true)
    (ih : ∀ y ∈ blockLists x, Safe allow y) : Safe allow x := by
  unfold blockTest at yes
  split at yes
  · intro _ _ _; rfl
  · intro q l active
    change (false || (Labels.inspect q _ l || (false || false))) = false
    rw [ih _ (.head _) q l active]
    rfl
  · contradiction

private theorem catchSafe (yes : catchTest dup x = true)
    (ih : ∀ y ∈ armLists x, Safe allow y) : Safe allow x := by
  unfold catchTest at yes
  split at yes
  · intro q l active
    change (false || (Labels.inspect q _ (Labels.clearPending q l) || false)) = false
    rw [blockSafe (Bool.and_eq_true_iff.mp yes).1 ih q _ (Ecma262.Grammar.Labels.clearPending_inIteration q active)]
    rfl
  · intro q l active
    change (false || (false || (false || (false ||
      (Labels.inspect q _ (Labels.clearPending q l) || false))))) = false
    rw [blockSafe (Bool.and_eq_true_iff.mp yes).1 ih q _ (Ecma262.Grammar.Labels.clearPending_inIteration q active)]
    rfl
  · contradiction

theorem finallySafe (yes : finallyTest dup x = true)
    (ih : ∀ y ∈ armLists x, Safe allow y) : Safe allow x := by
  unfold finallyTest at yes
  split at yes
  · intro q l active
    change (false || (Labels.inspect q _ l || false)) = false
    rw [blockSafe yes ih q l active]
    rfl
  · contradiction

theorem safe (yes : testWith dup x = true) (ih : ∀ y ∈ lists x, Safe allow y) : Safe allow x := by
  unfold testWith at yes
  split at yes
  · obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp yes
    intro q l active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z || false))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    rw [blockSafe b (fun _ m => ih _ (List.mem_append_left _ m)) q z h,
      catchSafe c (fun _ m => ih _ (List.mem_append_right _ m)) q z h]
    rfl
  · obtain ⟨b,f⟩ := Bool.and_eq_true_iff.mp yes
    intro q l active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z || false))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    rw [blockSafe b (fun _ m => ih _ (List.mem_append_left _ m)) q z h,
      finallySafe f (fun _ m => ih _ (List.mem_append_right _ m)) q z h]
    rfl
  · obtain ⟨bc,f⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp bc
    intro q l active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z ||
      (Labels.inspect q _ z || false)))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    rw [blockSafe b (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_left _ m))) q z h,
      catchSafe c (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_right _ m))) q z h,
      finallySafe f (fun _ m => ih _ (List.mem_append_right _ m)) q z h]
    rfl
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
