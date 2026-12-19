module

public import Ecma262.NormalizationProof.Preservation

@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Scalar (p : CodePoint) := p.val < 0xd800 ∨ 0xe000 ≤ p.val

def High (p : CodePoint) := 0xd800 ≤ p.val ∧ p.val < 0xdc00
def Low (p : CodePoint) := 0xdc00 ≤ p.val ∧ p.val < 0xe000

/-- A string's code point list can contain unpaired surrogates. It
cannot contain a lead immediately followed by a trail, because those
two code units would have been scanned together. -/
def Separated (prior : Prop) : List CodePoint → Prop
  | [] => True
  | p :: ps => ¬(prior ∧ Low p) ∧ Separated (High p) ps

theorem surrogate_starter (p : CodePoint) (h : 0xd800 ≤ p.val ∧ p.val < 0xe000) :
    ccc p = 0 := by
  have disjoint : (cccBlock p.val).all (fun pair => decide (pair.1 < 0xd800 ∨ 0xe000 ≤ pair.1)) =
      true := by
    unfold cccBlock
    repeat' split
    all_goals decide +kernel
  have lookup : (cccBlock p.val).lookup p.val = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair mem
    have := of_decide_eq_true (List.all_eq_true.mp disjoint _ mem)
    exact bne_iff_ne.mpr (by omega)
  rw [ccc,lookup]
  rfl

theorem mark_scalar (h : 0 < ccc p) : Scalar p := by
  unfold Scalar
  by_cases valid : p.val < 0xd800 ∨ 0xe000 ≤ p.val
  · exact valid
  have zero := surrogate_starter p (by omega)
  omega

theorem scalar_cons (p : CodePoint) (normal : Scalar p) (prev : Prop) (ps : List CodePoint) :
    Separated prev (p :: ps) ↔ Separated False ps := by
  have high : ¬ High p := by unfold Scalar at normal; unfold High; omega
  have low : ¬ Low p := by unfold Scalar at normal; unfold Low; omega
  simp [Separated,high,low]

theorem scalar_append (xs : List CodePoint) (present : xs ≠ [])
    (normal : ∀ p ∈ xs, Scalar p) (prev : Prop) (ps : List CodePoint) :
    Separated prev (xs ++ ps) ↔ Separated False ps := by
  induction xs generalizing prev with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.cons_append,scalar_cons _ (normal _ (.head _))]
    by_cases tail : xs = []
    · simp [tail]
    · exact ih tail (fun p mem => normal p (.tail _ mem)) False

theorem sep_prefix (pre : List CodePoint) {xs ys : List CodePoint}
    (same : ∀ prev : Prop, Separated prev xs ↔ Separated prev ys) (prev : Prop) :
    Separated prev (pre ++ xs) ↔ Separated prev (pre ++ ys) := by
  induction pre generalizing prev with
  | nil => exact same _
  | cons p ps ih =>
    simp only [List.cons_append,Separated,ih]

theorem Exchanges.separated (h : Exchanges xs ys) (prev : Prop) :
    Separated prev xs ↔ Separated prev ys := by
  induction h with
  | refl => rfl
  | swap pre a b post pair =>
    apply sep_prefix
    intro prev
    have first := mark_scalar (Nat.lt_trans pair.1 pair.2)
    have second := mark_scalar pair.1
    rw [scalar_cons a first,scalar_cons b second,scalar_cons b second,scalar_cons a first]
  | trans _ _ l r => exact l.trans r

theorem hangul_separated (p : CodePoint) (prev : Prop) (ps : List CodePoint) :
    Separated prev (hangulParts p ++ ps) ↔ Separated prev (p :: ps) := by
  unfold hangulParts
  split
  · rw [scalar_cons p (by unfold Scalar; omega)]
    dsimp only
    split <;> apply scalar_append _ (by simp)
    all_goals
      intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      unfold Scalar
    · rcases mem with rfl|rfl <;> dsimp <;> omega
    · rcases mem with rfl|rfl|rfl <;> dsimp <;> omega
  · rfl

theorem mapped_scalar (eq : decomposition p = .mapped p tag parts) :
    Scalar p ∧ parts.map source ≠ [] ∧ ∀ q ∈ parts.map source, Scalar q := by
  rcases direct_safe p with e|⟨_,_,e,nonempty,ranges,safe⟩
  · rw [eq] at e; contradiction
  rw [eq] at e; cases e
  refine ⟨ranges.2.2,by simpa using nonempty,?_⟩
  intro q mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact (safe _ h).2

theorem FullList.separated (h : FullList compat xs ys) :
    ∀ (prev : Prop) (tail : List CodePoint),
      Separated prev (ys ++ tail) ↔ Separated prev (xs ++ tail) := by
  induction h using FullList.rec (motive_1 := fun p result _ =>
      ∀ (prev : Prop) (tail : List CodePoint),
        Separated prev (result ++ tail) ↔ Separated prev (p :: tail)) with
  | point leaf => exact hangul_separated _ _ _
  | unchanged => rfl
  | mapped mapping _ _ ih =>
    obtain ⟨normal,ne,good⟩ := mapped_scalar mapping
    rw [ih,scalar_append _ ne good,scalar_cons _ normal]
  | nil => exact fun _ _ => Iff.rfl
  | cons _ _ single more =>
    intro prev tail
    rw [List.append_assoc,single,List.cons_append]
    simp only [Separated,more]

theorem decompose_separated (compat : Bool) (xs : List CodePoint) (prev : Prop) :
    Separated prev (decompose compat xs) ↔ Separated prev xs := by
  obtain ⟨_,mapping,path,_⟩ := (decompose_exact compat xs _).mp rfl
  rw [← path.separated]
  simpa using mapping.separated prev []

theorem normalized_separated (form : Form) (xs : List CodePoint) (prev : Prop) :
    Separated prev (normalizePoints form xs) ↔ Separated prev xs := by
  rw [← decompose_separated form.compatible (normalizePoints form xs),
    normalization_preserves,decompose_separated]

def lone (ps : List CodePoint) : List CodePoint :=
  ps.filter (fun p => decide (0xd800 ≤ p.val ∧ p.val < 0xe000))

theorem lone_append (xs ys : List CodePoint) : lone (xs ++ ys) = lone xs ++ lone ys :=
  List.filter_append xs ys

theorem lone_scalar (h : Scalar p) (xs : List CodePoint) : lone (p :: xs) = lone xs := by
  have no : ¬(0xd800 ≤ p.val ∧ p.val < 0xe000) := by unfold Scalar at h; omega
  simp [lone,no]

theorem Exchanges.lone (path : Exchanges xs ys) : Proof.lone xs = Proof.lone ys := by
  induction path with
  | refl => rfl
  | trans _ _ a b => exact a.trans b
  | swap pre a b post pair =>
    have first := mark_scalar (Nat.lt_trans pair.1 pair.2)
    have second := mark_scalar pair.1
    rw [lone_append,lone_append,lone_scalar first,lone_scalar second,lone_scalar second,
      lone_scalar first]

theorem lone_hangul (p : CodePoint) : lone (hangulParts p) = lone [p] := by
  unfold hangulParts
  split
  · rw [lone_scalar (p := p) (by unfold Scalar; omega)]
    dsimp only
    split
    · rw [lone_scalar (by unfold Scalar; dsimp; omega),lone_scalar (by unfold Scalar; dsimp; omega)]
    · rw [lone_scalar (by unfold Scalar; dsimp; omega),lone_scalar (by unfold Scalar; dsimp; omega),
        lone_scalar (by unfold Scalar; dsimp; omega)]
  · rfl

theorem FullList.lone (h : FullList compat xs ys) : Proof.lone ys = Proof.lone xs := by
  induction h using FullList.rec (motive_1 := fun p result _ => Proof.lone result = Proof.lone [p]) with
  | point => exact lone_hangul _
  | unchanged => rfl
  | mapped mapping _ _ ih =>
    obtain ⟨normal,_,all⟩ := mapped_scalar mapping
    rw [ih,lone_scalar normal]
    have none (ps : List CodePoint) (ok : ∀ q ∈ ps, Scalar q) : Proof.lone ps = [] := by
      induction ps with
      | nil => rfl
      | cons q ps prior =>
        rw [lone_scalar (ok _ (.head _))]
        exact prior (fun z mem => ok _ (.tail _ mem))
    exact none _ all
  | nil => rfl
  | @cons p ys xs zs _ _ first more =>
    rw [lone_append,first,more,← lone_append]
    rfl

theorem decomposition_lone (compat : Bool) (xs : List CodePoint) :
    lone (decompose compat xs) = lone xs := by
  obtain ⟨_,mapping,path,_⟩ := (decompose_exact compat xs _).mp rfl
  exact path.lone.symm.trans mapping.lone

/-- All four forms preserve every lone surrogate, with multiplicity
and order. UTF-16 decoding guarantees these are precisely the unpaired
code units in an ECMAScript input. -/
theorem normalization_lone (form : Form) (xs : List CodePoint) :
    lone (normalizePoints form xs) = lone xs := by
  rw [← decomposition_lone form.compatible (normalizePoints form xs),normalization_preserves,
    decomposition_lone]

end Ecma262.Runtime.Normalization.Proof
