module

public import Ecma262.NormalizationProof.DecompositionData
public import Ecma262.NormalizationProof.Ordering

@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

/- Canonical and compatibility decompositions are defined by recursive
use of the *direct* mappings. Only their immediate target code points
are read in this relation. The point case includes the algorithmic
Hangul decomposition. -/
mutual
inductive Full (compat : Bool) : CodePoint → List CodePoint → Prop where
  | point (leaf : decomposition p = .point p) : Full compat p (hangulParts p)
  | unchanged (tag : decomposition p = .mapped p true parts) (canonical : compat = false) :
      Full compat p [p]
  | mapped (mapping : decomposition p = .mapped p onlyCompat parts)
      (use : onlyCompat = false ∨ compat = true)
      (children : FullList compat (parts.map source) xs) : Full compat p xs
inductive FullList (compat : Bool) : List CodePoint → List CodePoint → Prop where
  | nil : FullList compat [] []
  | cons (first : Full compat p ys) (more : FullList compat xs zs) :
      FullList compat (p :: xs) (ys ++ zs)
end

theorem source_correct (p : CodePoint) : source (decomposition p) = p := by
  rcases direct p with eq|⟨_,_,eq,_⟩ <;> rw [eq] <;> rfl

theorem children_linked (h : decomposition p = .mapped p tag parts) :
    ∀ t ∈ parts, t = decomposition (source t) := by
  rcases direct p with eq|⟨_,_,eq,_,_,link⟩
  · rw [eq] at h; contradiction
  · rw [eq] at h; cases h; exact link

theorem expandList_map (compat : Bool) (parts : List Mapping)
    (link : ∀ t ∈ parts, t = decomposition (source t)) :
    expandList compat parts =
      (parts.map source).flatMap (fun p => expand compat (decomposition p)) := by
  induction parts with
  | nil => rfl
  | cons t ts ih =>
    rw [expandList,List.map_cons,List.flatMap_cons,← link t (.head _)]
    rw [ih (fun x mem => link x (.tail _ mem))]

theorem expansion_full (compat : Bool) (p : CodePoint) :
    Full compat p (expand compat (decomposition p)) := by
  have aux (t : Mapping) (eq : decomposition (source t) = t) :
      Full compat (source t) (expand compat t) := by
    induction t using Mapping.rec (motive_2 := fun ts =>
        (∀ t ∈ ts, t = decomposition (source t)) →
          FullList compat (ts.map source) (expandList compat ts)) with
    | point _ => exact .point eq
    | mapped p only parts ih =>
      change decomposition p = .mapped p only parts at eq
      rw [expand]
      split
      · rename_i keep
        simp at keep
        exact .unchanged (keep.1 ▸ eq) keep.2
      · rename_i proceed
        refine .mapped eq ?_ (ih (children_linked eq))
        cases only <;> cases compat <;> simp_all
    | nil => exact .nil
    | cons _ _ single more link =>
      exact .cons (single (link _ (.head _)).symm) (more fun x mem => link x (.tail _ mem))
  simpa only [source_correct] using aux (decomposition p) (by rw [source_correct])

theorem full_list (compat : Bool) (xs : List CodePoint) :
    FullList compat xs (xs.flatMap fun p => expand compat (decomposition p)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (expansion_full _ _) ih

theorem FullList.eq (h : FullList compat xs ys) :
    xs.flatMap (fun p => expand compat (decomposition p)) = ys := by
  induction h using FullList.rec (motive_1 := fun p result _ => expand compat (decomposition p) = result) with
  | point leaf => rw [leaf,expand]
  | unchanged tag canonical => rw [tag,canonical]; rfl
  | mapped mapping use _ ih =>
    rw [mapping,expand,expandList_map _ _ (children_linked mapping),ih]
    rcases use with h|h <;> simp [h]
  | nil => rfl
  | cons _ _ _ _ => simp_all

theorem decompose_exact (compat : Bool) (xs ys : List CodePoint) :
    decompose compat xs = ys ↔
      ∃ zs, FullList compat xs zs ∧ Exchanges zs ys ∧ InOrder ys := by
  constructor
  · rintro rfl
    exact ⟨_,full_list _ _,order_exchanges _,order_inOrder _⟩
  · rintro ⟨zs,mapping,exchanges,sorted⟩
    rw [decompose,mapping.eq]
    exact (order_exact _ _).mpr ⟨exchanges,sorted⟩

def Fixed (compat : Bool) (xs : List CodePoint) :=
  ∀ p ∈ xs, expand compat (decomposition p) = [p]

theorem hangul_fixed (compat : Bool) (eq : decomposition p = .point p) :
    Fixed compat (hangulParts p) := by
  intro q mem
  unfold hangulParts at mem
  split at mem
  · have bounds : 0x1100 ≤ q.val ∧ q.val < 0x11c3 := by
      dsimp only at mem
      split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      · rcases mem with rfl|rfl <;> dsimp <;> omega
      · rcases mem with rfl|rfl|rfl <;> dsimp <;> omega
    rw [jamo_point _ bounds,expand,hangulParts]
    split <;> first | omega | rfl
  · rename_i out
    obtain rfl := List.mem_singleton.mp mem
    rw [eq,expand,hangulParts,dite_eq_right out]

theorem FullList.fixed (h : FullList compat xs ys) : Fixed compat ys := by
  induction h using FullList.rec (motive_1 := fun _ result _ => Fixed compat result) with
  | point leaf => exact hangul_fixed _ leaf
  | unchanged tag canonical =>
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    rw [tag,canonical]; rfl
  | mapped _ _ _ ih => exact ih
  | nil => simp [Fixed]
  | cons _ _ a b => exact fun p mem => (List.mem_append.mp mem).elim (a p) (b p)

theorem Exchanges.fixed (e : Exchanges xs ys) (h : Fixed compat xs) : Fixed compat ys := by
  induction e with
  | refl => exact h
  | swap =>
    intro p mem
    apply h
    simp only [List.mem_append,List.mem_cons] at mem ⊢
    grind
  | trans _ _ l r => exact r (l h)

theorem Fixed.flat (h : Fixed compat xs) :
    xs.flatMap (fun p => expand compat (decomposition p)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,h _ (.head _),ih (fun y mem => h _ (.tail _ mem))]
    rfl

theorem decompose_idempotent (compat : Bool) (xs : List CodePoint) :
    decompose compat (decompose compat xs) = decompose compat xs := by
  obtain ⟨_,full,exchanges,sorted⟩ := (decompose_exact compat xs _).mp rfl
  rw [decompose,(exchanges.fixed full.fixed).flat,order_fixed sorted]

end Ecma262.Runtime.Normalization.Proof
