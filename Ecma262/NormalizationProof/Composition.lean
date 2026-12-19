module

public import Ecma262.NormalizationProof.Ordering
public import Ecma262.NormalizationProof.CompositionData

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

/- Unicode 18 §3.11.6, D115–D117. A reference implementation with no
cached starter, no cached maximum class, and no assumption that the
right operand of a composition must be a non-starter. -/
structure Located where
  beforeRev : List CodePoint
  starter : CodePoint
  afterRev : List CodePoint

def seek : List CodePoint → Option Located
  | [] => none
  | x :: xs =>
    if ccc x = 0 then some ⟨xs,x,[]⟩
    else (seek xs).map (fun m => {m with afterRev := x :: m.afterRev})

def clear (between : List CodePoint) (p : CodePoint) : Bool :=
  between.all (fun q => decide (0 < ccc q ∧ ccc q < ccc p))

theorem clear_iff (between : List CodePoint) (p : CodePoint) :
    clear between p = true ↔
      ¬∃ q ∈ between, ccc q = 0 ∨ ccc q ≥ ccc p := by
  simp only [clear,List.all_eq_true,decide_eq_true_eq,not_exists,not_and]
  exact ⟨fun h q mem => by have := h _ mem; omega,
    fun h q mem => by have := h _ mem; omega⟩

def referenceStep (rev : List CodePoint) (p : CodePoint) : List CodePoint :=
  match seek rev with
  | none => p :: rev
  | some m =>
    if clear m.afterRev p then
      match primaryComposite m.starter p with
      | some c => m.afterRev ++ c :: m.beforeRev
      | none => p :: rev
    else p :: rev

def reference (xs : List CodePoint) : List CodePoint :=
  (xs.foldl referenceStep []).reverse

def Positive (marks : List CodePoint) := ∀ q ∈ marks, 0 < ccc q

def SortedMarks (marks : List CodePoint) :=
  marks.Pairwise (fun a b => ccc b ≤ ccc a)

/-- The current prefix ends in non-starters of nondecreasing class.
Either the stored starter is genuine or no starter has been seen. -/
structure Accurate (s : Composition) : Prop where
  positive : Positive s.marksRev
  ordered : SortedMarks s.marksRev
  cache : match s.starter with
    | some a => ccc a = 0
    | none => s.finishedRev = []

private theorem seek_marks (marks : List CodePoint) (h : Positive marks)
    (a : CodePoint) (starter : ccc a = 0) (past : List CodePoint) :
    seek (marks ++ a :: past) = some ⟨past,a,marks⟩ := by
  induction marks with
  | nil => simp [seek,starter]
  | cons x xs ih =>
    have nz := Nat.ne_of_gt (h _ (.head _))
    simp [seek,nz,ih (fun y mem => h y (.tail _ mem))]

private theorem seek_none (marks : List CodePoint) (h : Positive marks) : seek marks = none := by
  induction marks with
  | nil => rfl
  | cons x xs ih =>
    have nz := Nat.ne_of_gt (h _ (.head _))
    simp [seek,nz,ih (fun y mem => h y (.tail _ mem))]

theorem seek_cached (ok : Accurate s) :
    seek s.outputRev = s.starter.map (fun a => ⟨s.finishedRev,a,s.marksRev⟩) := by
  have cache := ok.cache
  cases eq : s.starter with
  | some a =>
    rw [eq] at cache
    simpa [Composition.outputRev,eq] using seek_marks _ ok.positive a cache s.finishedRev
  | none =>
    rw [eq] at cache
    change s.finishedRev = [] at cache
    simpa [Composition.outputRev,eq,cache] using seek_none _ ok.positive

theorem clear_eq (pos : Positive marks) (sorted : SortedMarks marks) (p : CodePoint) :
    clear marks p = unblocked marks p := by
  cases marks with
  | nil => rfl
  | cons x xs =>
    have le := (List.pairwise_cons.mp sorted).1
    apply Bool.eq_iff_iff.mpr
    simp only [clear,List.all_eq_true,decide_eq_true_eq,unblocked]
    constructor
    · exact fun h => h x (.head _)
    · intro test q mem
      refine ⟨pos q mem,?_⟩
      rcases List.mem_cons.mp mem with rfl|tail
      · exact test.2
      · exact Nat.lt_of_le_of_lt (le _ tail) test.2

def retain (s : Composition) (p : CodePoint) : Composition :=
  if ccc p = 0 then ⟨s.outputRev,some p,[]⟩ else {s with marksRev := p :: s.marksRev}

theorem retain_output (s : Composition) (p : CodePoint) :
    (retain s p).outputRev = p :: s.outputRev := by
  unfold retain; split <;> rfl

theorem compose_cases (s : Composition) (p : CodePoint) :
    composeStep s p = match s.starter with
      | none => retain s p
      | some a =>
        if unblocked s.marksRev p then
          match primaryComposite a p with
          | none => retain s p
          | some c => {s with starter := some c}
        else retain s p := by
  unfold composeStep retain
  cases s.starter with
  | none => split <;> rfl
  | some a => cases unblocked s.marksRev p <;> cases pc : primaryComposite a p <;>
    by_cases h : ccc p = 0 <;> simp [h,pc]

theorem step_equivalent (ok : Accurate s) (p : CodePoint) :
    (composeStep s p).outputRev = referenceStep s.outputRev p := by
  rw [referenceStep,seek_cached ok,compose_cases]
  cases s.starter with
  | none => exact retain_output _ _
  | some a =>
    simp only [Option.map_some,clear_eq ok.positive ok.ordered]
    cases unblocked s.marksRev p <;> cases primaryComposite a p <;>
      first | rfl | exact retain_output _ _ | simp [Composition.outputRev]

/-- The next non-starter is at least as high as every unconsumed
mark in the active segment. The bound is vacuous at a starter. -/
def Frontier (marks : List CodePoint) : List CodePoint → Prop
  | [] => True
  | x :: _ => 0 < ccc x → ∀ q ∈ marks, ccc q ≤ ccc x

theorem empty_frontier (xs : List CodePoint) : Frontier [] xs := by cases xs <;> simp [Frontier]

theorem frontier_cons (h : InOrder (p :: xs)) (pos : 0 < ccc p)
    (bound : Frontier marks (p :: xs)) : Frontier (p :: marks) xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    intro positive q mem
    have no := h [] p x xs rfl
    unfold Reorderable at no
    have step : ccc p ≤ ccc x := by omega
    rcases List.mem_cons.mp mem with rfl|tail
    · exact step
    · exact Nat.le_trans (bound pos q tail) step

theorem retained_accurate (ok : Accurate s) (h : InOrder (p :: xs))
    (bound : Frontier s.marksRev (p :: xs)) :
    Accurate (retain s p) ∧ Frontier (retain s p).marksRev xs := by
  unfold retain
  split
  · rename_i eq
    exact ⟨⟨by simp [Positive],.nil,eq⟩,empty_frontier _⟩
  · rename_i ne
    have pos := Nat.pos_of_ne_zero ne
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨bound pos,ok.ordered⟩,ok.cache⟩,frontier_cons h pos bound⟩
    exact List.forall_mem_cons.mpr ⟨pos,ok.positive⟩

theorem replaced_accurate (ok : Accurate s) (h : InOrder (p :: xs))
    (bound : Frontier s.marksRev (p :: xs))
    (clearance : unblocked s.marksRev p = true) (found : primaryComposite a p = some c) :
    Accurate {s with starter := some c} ∧ Frontier s.marksRev xs := by
  refine ⟨⟨ok.positive,ok.ordered,composite_starter found⟩,?_⟩
  by_cases pos : 0 < ccc p
  · have incl := frontier_cons h pos bound
    cases xs with
    | nil => trivial
    | cons _ _ => exact fun next q mem => incl next q (.tail _ mem)
  · cases eq : s.marksRev with
    | nil => exact empty_frontier _
    | cons q qs =>
      rw [eq,unblocked,decide_eq_true_eq] at clearance
      omega

theorem step_accurate (ok : Accurate s) (h : InOrder (p :: xs))
    (bound : Frontier s.marksRev (p :: xs)) :
    Accurate (composeStep s p) ∧ Frontier (composeStep s p).marksRev xs := by
  rw [compose_cases]
  have keep := retained_accurate ok h bound
  cases s.starter with
  | none => exact keep
  | some a =>
    dsimp only
    split
    · rename_i allowed
      cases eq : primaryComposite a p with
      | none => exact keep
      | some c => exact replaced_accurate ok h bound allowed eq
    · exact keep

theorem fold_equivalent (ok : Accurate s) (h : InOrder xs) (bound : Frontier s.marksRev xs) :
    (xs.foldl composeStep s).outputRev = xs.foldl referenceStep s.outputRev := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    have sub : InOrder xs := fun pre x y post eq =>
      h (p :: pre) _ _ _ (congrArg (p :: ·) eq)
    obtain ⟨fresh,limit⟩ := step_accurate ok h bound
    rw [List.foldl_cons,List.foldl_cons,ih fresh sub limit,step_equivalent ok]

theorem compose_exact (h : InOrder xs) : compose xs = reference xs := by
  have init : Accurate {} := ⟨by simp [Positive],.nil,rfl⟩
  exact congrArg List.reverse (fold_equivalent init h (empty_frontier _))

theorem decompose_inOrder (compat : Bool) (xs : List CodePoint) :
    InOrder (decompose compat xs) := order_inOrder _

theorem compose_decomposition (compat : Bool) (xs : List CodePoint) :
    compose (decompose compat xs) = reference (decompose compat xs) :=
  compose_exact (decompose_inOrder _ _)

end Ecma262.Runtime.Normalization.Proof
