module

public import Ecma262.NormalizationProof.Composition
public import Ecma262.NormalizationProof.Inverse

@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem Exchanges.prepend (h : Exchanges xs ys) (pre : List CodePoint) :
    Exchanges (pre ++ xs) (pre ++ ys) := by
  induction h with
  | refl => exact .refl _
  | swap left a b post pair =>
    simpa only [List.append_assoc] using swap (pre ++ left) a b post pair
  | trans _ _ l r => exact l.trans r

/-- Re-expanding a composed pair places the second point just after the
original starter. D115 says exactly that each intervening mark may move
to the left of that point by one D108 exchange. -/
theorem move_back (marks : List CodePoint) (allowed : clear marks p = true) :
    Exchanges (p :: marks.reverse) (marks.reverse ++ [p]) := by
  induction marks with
  | nil => exact .refl _
  | cons x xs ih =>
    have pair : 0 < ccc x ∧ ccc x < ccc p :=
      of_decide_eq_true (List.all_eq_true.mp allowed x (.head _))
    have sub := ih (List.all_eq_true.mpr (fun y mem =>
      List.all_eq_true.mp allowed y (.tail _ mem)))
    rw [List.reverse_cons]
    apply ((sub.append [x]).trans)
    simpa only [List.append_assoc,List.singleton_append] using
      Exchanges.swap xs.reverse p x [] pair

def unpack (compat : Bool) (s : Composition) : List CodePoint :=
  s.outputRev.reverse.flatMap (raw compat)

theorem unpack_starter (fixed : Fixed compat marks) :
    unpack compat ⟨past,some a,marks⟩ =
      (past.reverse.flatMap (raw compat) ++ raw compat a) ++ marks.reverse := by
  have done : marks.reverse.flatMap (raw compat) = marks.reverse :=
    Fixed.flat (fun q mem => fixed q (List.mem_reverse.mp mem))
  simp only [unpack,Composition.outputRev,Option.toList_some,List.reverse_append,
    List.reverse_singleton,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,done]

theorem preserve_pair (ok : Accurate s) (current : s.starter = some a)
    (fixed : Fixed compat s.marksRev) (unchanged : raw compat p = [p])
    (allowed : unblocked s.marksRev p = true) (found : primaryComposite a p = some c) :
    Exchanges (unpack compat {s with starter := some c}) (unpack compat s ++ [p]) := by
  have path := move_back s.marksRev ((clear_eq ok.positive ok.ordered p).trans allowed)
  obtain ⟨past,cached,marks⟩ := s
  dsimp only at current fixed path ⊢
  subst cached
  rw [unpack_starter fixed,unpack_starter fixed,composite_raw compat found,unchanged]
  simpa only [List.append_assoc,List.singleton_append] using
    path.prepend (past.reverse.flatMap (raw compat) ++ raw compat a)

theorem preserve_step (ok : Accurate s) (fixed : Fixed compat s.marksRev)
    (unchanged : raw compat p = [p]) :
    Exchanges (unpack compat (composeStep s p)) (unpack compat s ++ [p]) ∧
      Fixed compat (composeStep s p).marksRev := by
  have keep : Exchanges (unpack compat (retain s p)) (unpack compat s ++ [p]) ∧
      Fixed compat (retain s p).marksRev := by
    constructor
    · simp only [unpack,retain_output,List.reverse_cons,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,unchanged,List.append_nil]
      exact .refl _
    · unfold retain
      split
      · simp [Fixed]
      · exact List.forall_mem_cons.mpr ⟨unchanged,fixed⟩
  rw [compose_cases]
  cases initial : s.starter with
  | none => exact keep
  | some a =>
    dsimp only
    split
    · rename_i allowed
      cases eq : primaryComposite a p with
      | none => exact keep
      | some c => exact ⟨preserve_pair ok initial fixed unchanged allowed eq,fixed⟩
    · exact keep

theorem preserve_fold (ok : Accurate s) (h : InOrder xs) (bound : Frontier s.marksRev xs)
    (fixed : Fixed compat s.marksRev) (full : Fixed compat xs) :
    Exchanges (unpack compat (xs.foldl composeStep s)) (unpack compat s ++ xs) := by
  induction xs generalizing s with
  | nil => rw [List.append_nil]; exact .refl _
  | cons p xs ih =>
    have sub : InOrder xs := fun pre x y post eq =>
      h (p :: pre) _ _ _ (congrArg (p :: ·) eq)
    obtain ⟨fresh,limit⟩ := step_accurate ok h bound
    obtain ⟨path,untouched⟩ := preserve_step ok fixed (full p (.head _))
    have last := path.append xs
    rw [List.append_assoc,List.singleton_append] at last
    exact (ih fresh sub limit untouched (fun q mem => full _ (.tail _ mem))).trans last

theorem compose_preserves (h : InOrder xs) (full : Fixed compat xs) :
    Exchanges ((compose xs).flatMap (raw compat)) xs :=
  preserve_fold (s := {}) ⟨by simp [Positive],.nil,rfl⟩ h (empty_frontier _)
    (by simp [Fixed]) full

theorem decompose_compose (compat : Bool) (xs : List CodePoint) :
    decompose compat (compose (decompose compat xs)) = decompose compat xs := by
  obtain ⟨_,full,exchanges,sorted⟩ := (decompose_exact compat xs _).mp rfl
  exact (order_exact _ _).mpr ⟨compose_preserves sorted (exchanges.fixed full.fixed),sorted⟩

theorem normalization_preserves (form : Form) (xs : List CodePoint) :
    decompose form.compatible (normalizePoints form xs) = decompose form.compatible xs := by
  unfold normalizePoints
  dsimp only
  split
  · exact decompose_compose _ _
  · exact decompose_idempotent _ _

/-- All four forms are idempotent, for arbitrary lists of Unicode code
points, including unassigned values, noncharacters and surrogates. -/
theorem normalize_idempotent (form : Form) (xs : List CodePoint) :
    normalizePoints form (normalizePoints form xs) = normalizePoints form xs := by
  have eq := normalization_preserves form xs
  unfold normalizePoints at *
  rw [eq]

theorem normal_equality (form : Form) (xs ys : List CodePoint) :
    normalizePoints form xs = normalizePoints form ys ↔
    decompose form.compatible xs = decompose form.compatible ys := by
  constructor
  · intro eq
    rw [← normalization_preserves form xs,← normalization_preserves form ys,eq]
  · intro eq
    unfold normalizePoints
    rw [eq]

end Ecma262.Runtime.Normalization.Proof
