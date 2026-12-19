module

public import Ecma262.Runtime.ExpressionCoverage.Total.Branches
public import Ecma262.Runtime.ExpressionCoverage.Total.Exceptions
public import Ecma262.Runtime.ExpressionCoverage.Total.HoistLabels
public import Ecma262.Runtime.ExpressionCoverage.Total.HoistClass
public import Ecma262.Runtime.ExpressionCoverage.Total.Lexical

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

private def Independent (x : Node) := ∀ (c : Labels.Context) (names : List JSString),
  Labels.inspect .nesting x c = Labels.inspect .nesting x {c with labels := names}

private theorem step (ih : ∀ y ∈ x.children, Independent y) : Independent x := by
  intro c names
  have down (s : Labels.Context) (ns : List JSString) :
      (x.children.map (Labels.inspect .nesting)).any (· s) =
      (x.children.map (Labels.inspect .nesting)).any (· {s with labels := ns}) := by
    rw [List.any_map,List.any_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨y,m,h⟩
      exact ⟨y,m,(ih y m s ns).symm.trans h⟩
    · rintro ⟨y,m,h⟩
      exact ⟨y,m,(ih y m s ns).trans h⟩
  unfold Labels.inspect at down ⊢
  rw [Ecma262.Grammar.Labels.fold_once]
  generalize x.children.map _ = below at down ⊢
  dsimp only [Labels.clearPending,Id.run,pure,Labels.illegalBody,Labels.badLabel]
  generalize x.symbol = tag
  cases tag with
  | none => rfl
  | some nt =>
    cases nt <;> first | rfl | exact down c names | dsimp only
    case IterationStatement => exact down {c with inIteration := true} names
    case SwitchStatement => exact down {c with inSwitch := true} names
    case LabelledStatement =>
      split <;> try rfl
      simp only [Bool.false_eq_true,ite_false]
      split <;> try rfl
      rename_i name _
      exact down {c with labels := c.labels ++ [name]} (names ++ [name])
    case ForInOfStatement =>
      simp only [Bool.and_false,Bool.false_eq_true,ite_false]
      exact down c names
    all_goals split <;> first | rfl | exact down c names

/-- A label changes the active label set but cannot change whether a
jump is enclosed by a switch or an iteration. This holds even for
subtrees containing further labelled statements. -/
theorem nesting_labels (x : Node) (c : Labels.Context) (names : List JSString) :
    Labels.inspect .nesting x c = Labels.inspect .nesting x {c with labels := names} := by
  suffices h : Independent x from h c names
  clear c names
  induction x using Node.rec (motive_2 := fun xs => ∀ y ∈ xs, Independent y) with
  | terminal => intro _ _; rfl
  | token _ _ _ ih | production _ _ _ _ ih => exact step ih
  | nil _ m => cases m
  | cons y ys head tail z m => exact (List.mem_cons.mp m).elim (fun eq => eq ▸ head) (tail z)

def Safe (l : Labels.Context) (x : Node) :=
  Labels.inspect .nesting x l = false ∧ isLabelledFunction x = false

def Good (l : Labels.Context) (x : Node) :=
  All (Safe l) (Flow.SwitchNested.expand Nested.eligible true x)

def Smaller (l : Labels.Context) (x : Node) :=
  ∀ {ts ρ xs}, Below x (.production .Statement ts ρ xs) →
    Labels.inspect .nesting (.production .Statement ts ρ xs) l = false →
    isLabelledFunction (.production .Statement ts ρ xs) = false → Good l (.production .Statement ts ρ xs)

theorem Smaller.down (ih : Smaller l x) (pos : Within x y) : Smaller l y :=
  fun here => ih (pos.below here)

private theorem both {a b : Query} (u : All (Safe l) a) (v : All (Safe l) b) :
    All (Safe l) (a.pair b) := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨u.1,v.1⟩,?_⟩
  intro y mem
  exact (List.mem_append.mp mem).elim (u.2 y) (v.2 y)

private theorem each {qs : List Query} (proof : ∀ q ∈ qs, All (Safe l) q) :
    All (Safe l) (.all qs) := by
  refine ⟨List.all_eq_true.mpr (fun q m => (proof q m).1),?_⟩
  intro y m
  obtain ⟨q,m,mem⟩ := List.mem_flatMap.mp m
  exact (proof q m).2 y mem

private theorem check {b : Bool} (yes : b = true) : All (Safe l) (.check b) :=
  ⟨yes,fun _ m => nomatch m⟩

private theorem offer (h : Nested.special (.production .StatementListItem ts ρ xs) = true) :
    Nested.eligible (.production .StatementListItem ts ρ xs) = true := h

private theorem item (site : Site ctx (.production .StatementListItem ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementListItem ts ρ xs) l = false)
    (ih : Smaller l (.production .StatementListItem ts ρ xs)) :
    Good l (.production .StatementListItem ts ρ xs) := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ last =>
    cases last
    rw [Good,Flow.SwitchNested.expand]
    split
    · exact check rfl
    · rename_i no
      apply ih (child (.head _)) (Bool.or_eq_false_iff.mp safe).1
      apply Bool.eq_false_iff.mpr
      intro yes
      apply no
      apply offer
      unfold Nested.special
      exact Bool.or_eq_true_iff.mpr (.inr (Hoist.labelled site yes))
  · cases h with | call decl last =>
    cases last
    obtain ⟨r,m,d⟩ := row decl rfl (by decide)
    change r ∈ [_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    all_goals
      cases d with | call _ endRow =>
      cases endRow
      rw [Good,Flow.SwitchNested.expand]
      apply check
      apply Bool.or_eq_true_iff.mpr
      first
      | exact .inl (lexical site)
      | right
        apply offer
        unfold Nested.special
        simp only [Bool.or_eq_true]
        first
        | exact .inl (.inl (Hoist.declaration site))
        | exact .inl (.inr (Hoist.localClass site))

private theorem statements {ts : Grammar.Stream} {ρ : Env} {xs : List Node} (site : Site ctx (.production .StatementList ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementList ts ρ xs) l = false)
    (ih : Smaller l (.production .StatementList ts ρ xs)) :
    Good l (.production .StatementList ts ρ xs) := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call _ last =>
    cases last
    rw [Good,Flow.SwitchNested.expand]
    exact item (site.down ⟨[0],rfl⟩) (Bool.or_eq_false_iff.mp safe).1 (ih.down ⟨[0],rfl⟩)
  · cases h with | call _ rest =>
    cases rest with | call _ last =>
    cases last
    change (Labels.inspect .nesting _ l || (Labels.inspect .nesting _ l || false)) = false at safe
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp safe
    rw [Good,Flow.SwitchNested.expand]
    exact both (statements (site.down ⟨[0],rfl⟩) a (ih.down ⟨[0],rfl⟩))
      (item (site.down ⟨[1],rfl⟩) (Bool.or_eq_false_iff.mp b).1 (ih.down ⟨[1],rfl⟩))
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

private theorem ordinary (safe : Labels.inspect .nesting x l = false)
    (plain : isLabelledFunction x = false) : All (Safe l) (.given x) := by
  refine ⟨Bool.not_eq_true' _ |>.mpr plain,?_⟩
  intro y mem
  cases List.mem_singleton.mp mem
  exact ⟨safe,plain⟩

private theorem statement (site : Site ctx (.production .Statement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ xs) l = false)
    (plain : isLabelledFunction (.production .Statement ts ρ xs) = false)
    (ih : Smaller l (.production .Statement ts ρ xs)) :
    Good l (.production .Statement ts ρ xs) := by
  by_cases cond : ∃ a α ys, xs = [.production .IfStatement a α ys]
  · obtain ⟨_,_,_,rfl⟩ := cond
    exact Branches.expand (Safe l) site safe ih
  rw [Good,Flow.SwitchNested.expand.eq_def]
  split
  case h_18 => rename_i impossible; exact (impossible _ _ _ rfl).elim
  all_goals rename_i eq; cases eq
  all_goals first | exact (cond ⟨_,_,_,rfl⟩).elim | exact check rfl | exact ordinary safe plain | skip
  · change ((false || (Labels.inspect .nesting _ l || (false || false))) || false || false) = false at safe
    simp only [Bool.or_false,Bool.false_or] at safe
    exact both (check (Bool.or_eq_true_iff.mpr (.inr rfl)))
      (statements (site.down ⟨[0,0,1],rfl⟩) safe (ih.down ⟨[0,0,1],rfl⟩))
  · rw [ite_eq_left (tryChecks site).2]
    apply each
    intro q m
    obtain ⟨⟨y,mem⟩,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,_,rfl⟩ := Flow.Exceptions.production mem
    have pos := (Flow.Exceptions.below mem).position
    exact statements (site.down pos) (tryList safe mem) (ih.down pos)
  · apply both (check rfl)
    apply ih ⟨⟨[0,4],rfl⟩,by simp; omega⟩
    · change ((false || (false || (false || (false || (Labels.inspect .nesting _ l || false))))) || false) = false at safe
      simpa only [Bool.or_false,Bool.false_or] using safe
    · have valid := site.cert.withBody ⟨[0],rfl⟩
      apply Bool.eq_false_iff.mpr
      intro yes
      simp [LoopAudit.accepted,validStatementNode,Node.symbol,StatementErrors.direct,Node.children,yes] at valid
  · rename_i _ _ _ id a cs sep _ _ ns b ys
    apply both
    · obtain ⟨_,p⟩ := generated (site.down ⟨[0],rfl⟩)
      obtain ⟨_,m,h⟩ := row p rfl (by decide)
      cases List.mem_singleton.mp m
      cases h with | call _ rest =>
      cases rest with | word colon _ =>
      apply check
      rw [plain,colon]
      rfl
    · apply ih ⟨⟨[0,2,0],rfl⟩,by simp; omega⟩
      · change ((match identifierStringValue (.production .LabelIdentifier id a cs) with
          | some label => (false || (false || ((Labels.inspect .nesting
            (.production .Statement ns b ys) {l with labels := l.labels ++ [label]} || false) || false)))
          | _ => true) || false) = false at safe
        split at safe
        · rename_i label _
          rw [nesting_labels _ l (l.labels ++ [label])]
          simpa only [Bool.or_false,Bool.false_or] using safe
        · contradiction
      · change ((false || (false || ((false || (isLabelledFunction _ || false)) || false))) || false) = false at plain
        simpa only [Bool.or_false,Bool.false_or] using plain

end Expansion

theorem expand {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (site : Site ctx (.production .Statement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .Statement ts ρ xs) l = false)
    (plain : isLabelledFunction (.production .Statement ts ρ xs) = false) :
    All (fun y => Labels.inspect .nesting y l = false ∧ isLabelledFunction y = false)
      (Flow.SwitchNested.expand Nested.eligible true (.production .Statement ts ρ xs)) := by
  apply Expansion.statement site safe plain
  intro a α ys below ok direct
  exact expand (site.down below.position) ok direct
termination_by sizeOf (Node.production .Statement ts ρ xs)
decreasing_by exact below.smaller

end Ecma262.Runtime.ExpressionCoverage.Total
