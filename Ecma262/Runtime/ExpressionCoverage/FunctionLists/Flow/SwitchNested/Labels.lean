module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

open Exceptions (blockTest catchTest finallyTest blockLists armLists lists)
open Switch (Inner)
open Jumps (Safe)
variable {l : Labels.Context}

private theorem blockSafe (yes : blockTest false x = true)
    (ih : ∀ y ∈ blockLists x, Inner allow y) : Inner allow x := by
  unfold blockTest at yes
  split at yes
  · intro _ _ _ _; rfl
  · intro q l act active
    change (false || (Labels.inspect q _ l || (false || false))) = false
    rw [ih _ (.head _) q l act active]
    rfl
  · contradiction

private theorem catchSafe (yes : catchTest false x = true)
    (ih : ∀ y ∈ armLists x, Inner allow y) : Inner allow x := by
  unfold catchTest at yes
  split at yes
  · intro q l act active
    change (false || (Labels.inspect q _ (Labels.clearPending q l) || false)) = false
    rw [blockSafe (Bool.and_eq_true_iff.mp yes).1 ih q _ (by cases q <;> exact act) (Ecma262.Grammar.Labels.clearPending_inIteration q active)]
    rfl
  · intro q l act active
    change (false || (false || (false || (false ||
      (Labels.inspect q _ (Labels.clearPending q l) || false))))) = false
    rw [blockSafe (Bool.and_eq_true_iff.mp yes).1 ih q _ (by cases q <;> exact act) (Ecma262.Grammar.Labels.clearPending_inIteration q active)]
    rfl
  · contradiction

private theorem finallySafe (yes : finallyTest false x = true)
    (ih : ∀ y ∈ armLists x, Inner allow y) : Inner allow x := by
  unfold finallyTest at yes
  split at yes
  · intro q l act active
    change (false || (Labels.inspect q _ l || false)) = false
    rw [blockSafe yes ih q l act active]
    rfl
  · contradiction

private theorem trySafe (yes : Exceptions.testWith false x = true) (ih : ∀ y ∈ lists x, Inner allow y) : Inner allow x := by
  unfold Exceptions.testWith at yes
  split at yes
  · obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp yes
    intro q l act active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z || false))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    have zact : z.inSwitch = true := by cases q <;> exact act
    rw [blockSafe b (fun _ m => ih _ (List.mem_append_left _ m)) q z zact h,
      catchSafe c (fun _ m => ih _ (List.mem_append_right _ m)) q z zact h]
    rfl
  · obtain ⟨b,f⟩ := Bool.and_eq_true_iff.mp yes
    intro q l act active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z || false))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    have zact : z.inSwitch = true := by cases q <;> exact act
    rw [blockSafe b (fun _ m => ih _ (List.mem_append_left _ m)) q z zact h,
      finallySafe f (fun _ m => ih _ (List.mem_append_right _ m)) q z zact h]
    rfl
  · obtain ⟨bc,f⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp bc
    intro q l act active
    let z := Labels.clearPending q l
    change ((false || (Labels.inspect q _ z || (Labels.inspect q _ z ||
      (Labels.inspect q _ z || false)))) || false) = false
    have h := Ecma262.Grammar.Labels.clearPending_inIteration q active
    have zact : z.inSwitch = true := by cases q <;> exact act
    rw [blockSafe b (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_left _ m))) q z zact h,
      catchSafe c (fun _ m => ih _ (List.mem_append_left _ (List.mem_append_right _ m))) q z zact h,
      finallySafe f (fun _ m => ih _ (List.mem_append_right _ m)) q z zact h]
    rfl
  · contradiction


theorem inner {x : Node} (h : All (Safe allow) (expand (fun _ => false) false x)) : Inner allow x := by
  rw [expand.eq_def] at h
  split at h <;> subst_vars
  · intro q l a b
    change (Labels.inspect q _ l || false) = false
    rw [inner h q l a b];rfl
  · intro q l a b
    let z := Labels.clearPending q l
    change (Labels.inspect q _ z || (Labels.inspect q _ z || false)) = false
    rw [(inner h.pair.1).next q l a b,(inner h.pair.2).next q l a b];rfl
  · intro q l a b
    change (Labels.inspect q _ l || false) = false
    rw [inner h q l a b];rfl
  · intro _ _ _ _;rfl
  · intro _ _ _ _;rfl
  · intro q l a b
    let z := Labels.clearPending q l
    change ((((false || (Labels.inspect q _ z || (false || false))) || false) || false)) = false
    rw [(inner h.pair.2).next q l a b];rfl
  · exact Switch.one_closed (plain h) (inner h)
  · exact Switch.two_closed (plain h.pair.1) (plain h.pair.2) (inner h.pair.1) (inner h.pair.2)
  · cases h.check
  · cases h.pair.1.check
  · cases h.pair.1.check
  · cases h.check
  · split at h
    · rename_i valid
      exact trySafe (ordinary valid) fun _ mem => inner (h.each mem)
    · exact fun q l _ a => h.given q l a
  · cases h.pair.1.check
  · have pass := h.pair.1.check; simp at pass
  · intro q l switch _
    cases q <;> first | rfl | change ((true && !l.inIteration && !l.inSwitch) || false) = false; simp [switch]
  · exact fun q l _ a => h.given q l a
  · cases h.check
termination_by sizeOf x
decreasing_by
  all_goals subst_vars; first | exact (Exceptions.below mem).smaller | simp; omega

theorem safe (yes : test (fun _ => false) false x = true) (ih : ∀ y ∈ branches (fun _ => false) false x, Safe allow y) : Safe allow x :=
  Switch.safeInner (Bool.and_eq_true_iff.mp yes).1 fun _ mem => inner (All.start yes ih mem)

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
