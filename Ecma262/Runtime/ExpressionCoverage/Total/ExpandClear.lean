module

public import Ecma262.Runtime.ExpressionCoverage.Total.Expand

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists
open Nested (Site)
open Flow.SwitchNested (All Query)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {x y : Node} {l : Labels.Context}
  {ts us vs ws : Grammar.Stream} {ρ σ τ υ : Env} {xs ys zs : List Node}

namespace Expansion

private def WithinIteration (x : Node) := ∀ (c : Labels.Context) (flag : Bool), c.inIteration = true →
  Labels.inspect .nesting x c = Labels.inspect .nesting x {c with inSwitch := flag}

private theorem stableStep (ih : ∀ y ∈ x.children, WithinIteration y) : WithinIteration x := by
  intro c flag iter
  have down (s : Labels.Context) (on : s.inIteration = true) :
      (x.children.map (Labels.inspect .nesting)).any (· s) =
      (x.children.map (Labels.inspect .nesting)).any (· {s with inSwitch := flag}) := by
    rw [List.any_map,List.any_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨y,m,h⟩
      exact ⟨y,m,(ih y m s flag on).symm.trans h⟩
    · rintro ⟨y,m,h⟩
      exact ⟨y,m,(ih y m s flag on).trans h⟩
  unfold Labels.inspect at down ⊢
  rw [Ecma262.Grammar.Labels.fold_once]
  generalize x.children.map _ = below at down ⊢
  dsimp only [Labels.clearPending,Id.run,pure,Labels.illegalBody,Labels.badLabel]
  generalize x.symbol = tag
  cases tag with
  | none => rfl
  | some nt =>
    cases nt <;> first | rfl | exact down c iter | dsimp only
    case IterationStatement => exact down {c with inIteration := true} rfl
    case BreakStatement => simp [Labels.jump,iter]
    case LabelledStatement =>
      split <;> try rfl
      simp only [Bool.false_eq_true,ite_false]
      split <;> try rfl
      rename_i name _
      exact down {c with labels := c.labels ++ [name]} iter
    case ForInOfStatement =>
      simp only [Bool.and_false,Bool.false_eq_true,ite_false]
      exact down c iter
    all_goals split <;> first | rfl | exact down c iter

/-- Within an iteration the test for a bare break is already satisfied.
All other nesting checks agree regardless of the switch flag. -/
private theorem inLoop (x : Node) : WithinIteration x := by
  induction x using Node.rec (motive_2 := fun xs => ∀ y ∈ xs, WithinIteration y) with
  | terminal => intro _ _ _; rfl
  | token _ _ _ ih | production _ _ _ _ ih => exact stableStep ih
  | nil _ m => cases m
  | cons y ys head tail z m => exact (List.mem_cons.mp m).elim (fun eq => eq ▸ head) (tail z)


private abbrev queue (x : Node) := (Flow.SwitchNested.expand Nested.eligible true x).todo

/-- Every emitted statement is itself a leaf of this traversal. -/
private theorem fixed {x : Node} (mem : y ∈ queue x) : y ∈ queue y := by
  unfold queue at mem
  generalize eq : Flow.SwitchNested.expand Nested.eligible true x = q at mem
  have unfolded := eq
  rw [Flow.SwitchNested.expand.eq_def] at unfolded
  split at unfolded <;> (subst_vars; rw [←unfolded] at mem)
  case h_3 =>
    split at mem
    · contradiction
    · exact fixed mem
  case h_13 =>
    split at mem
    · obtain ⟨u,m,h⟩ := List.mem_flatMap.mp mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact fixed h
    · rename_i deny
      cases List.mem_singleton.mp mem
      rw [queue,Flow.SwitchNested.expand,ite_eq_right deny]
      exact .head _
  case h_17 =>
    cases List.mem_singleton.mp mem
    rw [queue,←unfolded]
    exact .head _
  case h_2 | h_8 => rcases List.mem_append.mp mem with a|a <;> exact fixed a
  all_goals first | contradiction | exact fixed mem
termination_by sizeOf x
decreasing_by
  all_goals subst_vars; first | exact (Flow.Exceptions.below v.property).smaller | simp; omega

private theorem notBelow (mem : x ∈ queue y) (less : sizeOf y < sizeOf x) : False :=
  Nat.not_lt_of_ge (Flow.SwitchNested.found mem).1.le less

private theorem conditional
    (site : Site ctx (.production .Statement ts ρ [.production .IfStatement us σ ys]))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .IfStatement us σ ys]) l = false)
    (self : let x := Node.production .Statement ts ρ [.production .IfStatement us σ ys]
      x ∈ queue x) : False := by
  let x := Node.production .Statement ts ρ [.production .IfStatement us σ ys]
  have proof := Branches.expand (fun z => z ≠ x) site safe (by
    intro a α cs below ok no
    refine ⟨(expand (site.down below.position) ok no).1,?_⟩
    rintro z mem rfl
    exact notBelow mem below.smaller)
  exact proof.2 x self rfl

private theorem block
    (p : StatementAudit.Bindings.Retained c .BlockStatement (.production .BlockStatement us σ ys))
    (self : let x := Node.production .Statement ts ρ [.production .BlockStatement us σ ys]
      x ∈ queue x) : False := by
  obtain ⟨_,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  cases h with | call sub rest =>
  cases rest
  obtain ⟨a,m,h⟩ := row sub rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | word _ h =>
    cases h with | word _ h =>
    cases h
    dsimp only [queue] at self
    rw [Flow.SwitchNested.expand] at self
    contradiction
  · cases h with | word _ h =>
    cases h with | call _ h =>
    cases h with | word _ h =>
    cases h
    dsimp only [queue] at self
    rw [Flow.SwitchNested.expand] at self
    exact notBelow self (by simp; omega)

private theorem breakable
    (p : StatementAudit.Bindings.Retained c .BreakableStatement (.production .BreakableStatement us σ ys))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ [.production .BreakableStatement us σ ys]) l = false) :
    Labels.inspect .nesting (.production .Statement ts ρ [.production .BreakableStatement us σ ys])
      {l with inSwitch := false} = false := by
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ rest =>
    cases rest
    rename_i zs vs τ _
    let i := Node.production .IterationStatement vs τ zs
    change ((Labels.inspect .nesting i l || false) || false) = false at safe
    change ((Labels.inspect .nesting i {l with inSwitch := false} || false) || false) = false
    have same := inLoop i {l with inIteration := true} false rfl
    change Labels.inspect .nesting i l = Labels.inspect .nesting i {l with inSwitch := false} at same
    rw [←same]
    exact safe
  · cases h with | call _ rest =>
    cases rest
    exact safe

private theorem label
    (p : StatementAudit.Bindings.Retained c .LabelledStatement (.production .LabelledStatement us σ ys))
    (plain : isLabelledFunction (.production .Statement ts ρ [.production .LabelledStatement us σ ys]) = false)
    (self : let x := Node.production .Statement ts ρ [.production .LabelledStatement us σ ys]
      x ∈ queue x) : False := by
  obtain ⟨_,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  cases h with | call _ h =>
  cases h with | word _ h =>
  cases h with | call item h =>
  cases h
  obtain ⟨a,m,h⟩ := row item rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ h =>
    cases h
    dsimp only [queue] at self
    rw [Flow.SwitchNested.expand] at self
    exact notBelow self (by simp; omega)
  · cases h with | call _ h =>
    cases h
    contradiction

private theorem jump
    (p : StatementAudit.Bindings.Retained c .BreakStatement (.production .BreakStatement us σ ys))
    (self : let x := Node.production .Statement ts ρ [.production .BreakStatement us σ ys]
      x ∈ queue x) :
    Labels.inspect .nesting (.production .Statement ts ρ [.production .BreakStatement us σ ys]) l = false := by
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | word _ h =>
    cases h with | word _ h =>
    cases h
    dsimp only [queue] at self
    rw [Flow.SwitchNested.expand] at self
    contradiction
  · cases h with | word _ h =>
    cases h with | call _ h =>
    cases h with | word _ h =>
    cases h
    rfl

private theorem withBody
    (p : StatementAudit.Bindings.Retained c .WithStatement (.production .WithStatement us σ ys))
    (self : let x := Node.production .Statement ts ρ [.production .WithStatement us σ ys]
      x ∈ queue x) : False := by
  obtain ⟨_,m,h⟩ := row p rfl (by decide)
  cases List.mem_singleton.mp m
  cases h with | word _ h =>
  cases h with | word _ h =>
  cases h with | call _ h =>
  cases h with | word _ h =>
  cases h with | call _ h =>
  cases h
  dsimp only [queue] at self
  rw [Flow.SwitchNested.expand] at self
  exact notBelow self (by simp; omega)

private theorem tried
    (site : Site ctx (.production .Statement ts ρ [.production .TryStatement us σ ys]))
    (self : let x := Node.production .Statement ts ρ [.production .TryStatement us σ ys]
      x ∈ queue x) : False := by
  dsimp only [queue] at self
  rw [Flow.SwitchNested.expand,ite_eq_left (tryChecks site).2] at self
  obtain ⟨u,m,h⟩ := List.mem_flatMap.mp self
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
  exact notBelow h (Flow.Exceptions.below v.property).smaller

/-- Grammar inversion excludes every construct that expansion enters.
A remaining break always has a label. A remaining breakable statement
installs its own loop or switch target. -/
theorem clear (site : Site ctx (.production .Statement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ xs) l = false)
    (plain : isLabelledFunction (.production .Statement ts ρ xs) = false)
    (self : let x := Node.production .Statement ts ρ xs; x ∈ queue x) :
    Labels.inspect .nesting (.production .Statement ts ρ xs) {l with inSwitch := false} = false := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨a,m,h⟩ := row p rfl (by decide)
  change a ∈ [_,_,_,_,_,_,_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases h with | call actual last =>
    cases last
    first
    | exact safe
    | exact (block actual self).elim
    | exact (conditional site safe self).elim
    | exact breakable actual safe
    | exact jump actual self
    | exact (withBody actual self).elim
    | exact (label actual plain self).elim
    | exact (tried site self).elim

end Expansion

/-- Open statements retain the iteration context. A direct break
belonging to this switch has already been handled by expansion. -/
theorem expand_clear
    (site : Site ctx (.production .Statement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ xs) l = false)
    (plain : isLabelledFunction (.production .Statement ts ρ xs) = false) :
    All (fun y => Labels.inspect .nesting y {l with inSwitch := false} = false ∧
      isLabelledFunction y = false)
      (Flow.SwitchNested.expand Nested.eligible true (.production .Statement ts ρ xs)) := by
  have proof := expand site safe plain
  refine ⟨proof.1,?_⟩
  intro y mem
  obtain ⟨pos,_,_,_,rfl⟩ := Flow.SwitchNested.found mem
  obtain ⟨ok,no⟩ := proof.2 _ mem
  exact ⟨Expansion.clear (site.down pos) ok no (Expansion.fixed mem),no⟩

end Ecma262.Runtime.ExpressionCoverage.Total
