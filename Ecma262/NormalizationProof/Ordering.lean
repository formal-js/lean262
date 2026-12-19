module

public import Ecma262.Runtime.Normalization

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

/- Unicode 18 §3.11.5 D108–D109. Model each legal adjacent exchange
in the original (forward) direction. Neither a canonical ordering nor
a particular choice of exchanges is assumed in the input. -/
def Reorderable (a b : CodePoint) := 0 < ccc b ∧ ccc b < ccc a

inductive Exchanges : List CodePoint → List CodePoint → Prop where
  | refl (xs) : Exchanges xs xs
  | swap (pre : List CodePoint) (a b : CodePoint) (post : List CodePoint)
      (pair : Reorderable a b) :
      Exchanges (pre ++ a :: b :: post) (pre ++ b :: a :: post)
  | trans : Exchanges xs ys → Exchanges ys zs → Exchanges xs zs

def InOrder (xs : List CodePoint) : Prop :=
  ∀ pre a b post, xs = pre ++ a :: b :: post → ¬Reorderable a b

theorem Exchanges.append (h : Exchanges xs ys) (tail : List CodePoint) :
    Exchanges (xs ++ tail) (ys ++ tail) := by
  induction h with
  | refl => exact .refl _
  | swap pre a b post pair =>
    simpa only [List.append_assoc,List.cons_append] using swap pre a b (post ++ tail) pair
  | trans _ _ l r => exact l.trans r

theorem insertion_swaps (rev : List CodePoint) (p : CodePoint) :
    Exchanges (rev.reverse ++ [p]) (insertMark p rev).reverse := by
  induction rev with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [insertMark]
    split
    · rename_i pair
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      apply (Exchanges.swap xs.reverse x p [] pair).trans
      simpa only [List.append_assoc,List.singleton_append] using ih.append [x]
    · simp only [List.reverse_cons]
      exact .refl _

private theorem fold_exchanges (xs rev : List CodePoint) :
    Exchanges (rev.reverse ++ xs) (xs.foldl (fun acc x => insertMark x acc) rev).reverse := by
  induction xs generalizing rev with
  | nil => rw [List.append_nil]; exact .refl _
  | cons x xs ih =>
    have step := (insertion_swaps rev x).append xs
    rw [List.append_assoc,List.singleton_append] at step
    exact step.trans (ih _)

theorem order_exchanges (xs : List CodePoint) : Exchanges xs (canonicalOrder xs) :=
  fold_exchanges xs []

/-- Adjacent order on the reverse accumulator. -/
inductive Descending : List CodePoint → Prop where
  | nil : Descending []
  | single : Descending [x]
  | next (ordered : ¬Reorderable y x) (tail : Descending (y::ys)) :
      Descending (x::y::ys)

theorem Descending.tail (h : Descending (x::xs)) : Descending xs := by
  cases h with
  | single => exact .nil
  | next _ tail => exact tail

theorem Descending.first (h : Descending (x::y::ys)) : ¬Reorderable y x := by
  cases h with | next order _ => exact order

theorem Descending.drop_left (pre : List CodePoint) (h : Descending (pre ++ xs)) :
    Descending xs := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => exact ih h.tail

theorem Descending.insert (h : Descending xs) (p : CodePoint) : Descending (insertMark p xs) := by
  induction xs with
  | nil => exact .single
  | cons x xs ih =>
    rw [insertMark]
    split
    · rename_i pair
      have sub := ih h.tail
      cases xs with
      | nil => exact .next (by unfold Reorderable; omega) sub
      | cons y ys =>
        have previous := h.first
        rw [insertMark] at sub ⊢
        by_cases small : 0 < ccc p ∧ ccc p < ccc y <;> simp only [small,↓reduceIte] at sub ⊢
        · exact .next previous sub
        · exact .next (by unfold Reorderable; omega) sub
    · rename_i stop
      exact .next stop h

theorem fold_descending (xs rev : List CodePoint) (h : Descending rev) :
    Descending (xs.foldl (fun acc x => insertMark x acc) rev) := by
  induction xs generalizing rev with
  | nil => exact h
  | cons x xs ih => exact ih _ (h.insert x)

theorem descending_iff (xs : List CodePoint) : Descending xs.reverse ↔ InOrder xs := by
  constructor
  · rintro h pre a b post rfl
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at h
    exact (Descending.drop_left post.reverse h).first
  · suffices aux : ∀ ys : List CodePoint, InOrder ys.reverse → Descending ys by
      intro h
      apply aux
      rwa [List.reverse_reverse]
    intro ys
    induction ys with
    | nil => exact fun _ => .nil
    | cons x xs ih =>
      intro h
      cases xs with
      | nil => exact .single
      | cons y ys =>
        refine .next (h ys.reverse y x [] ?_) (ih ?_)
        · simp
        · intro pre a b post eq
          apply h pre a b (post ++ [x])
          rw [List.reverse_cons,eq]
          simp

theorem order_inOrder (xs : List CodePoint) : InOrder (canonicalOrder xs) := by
  apply (descending_iff _).mp
  unfold canonicalOrder
  rw [List.reverse_reverse]
  exact fold_descending xs [] .nil

theorem order_fixed (h : InOrder xs) : canonicalOrder xs = xs := by
  have aux (rev : List CodePoint) (sorted : Descending rev) :
      rev.reverse.foldl (fun acc x => insertMark x acc) [] = rev := by
    induction rev with
    | nil => rfl
    | cons x xs ih =>
      rw [List.reverse_cons,List.foldl_append,ih sorted.tail,List.foldl_cons,List.foldl_nil]
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [insertMark]
        exact ite_eq_right sorted.first
  have eq := aux xs.reverse ((descending_iff xs).mpr h)
  rw [List.reverse_reverse] at eq
  rw [canonicalOrder,eq,List.reverse_reverse]

private theorem commute (pair : Reorderable a b) (xs : List CodePoint) :
    insertMark b (insertMark a xs) = insertMark a (insertMark b xs) := by
  unfold Reorderable at pair
  induction xs with
  | nil =>
    simp only [insertMark]
    split <;> try omega
    split <;> try omega
    rfl
  | cons x xs ih =>
    by_cases hi : ccc a < ccc x
    · have aPos : 0 < ccc a := by omega
      have bLt : ccc b < ccc x := by omega
      simp only [insertMark,aPos,pair.1,hi,bLt,and_self,↓reduceIte,ih]
    · by_cases mid : ccc b < ccc x
      · simp [insertMark,mid,hi,pair.1,pair.2]
      · have rev : ¬ccc a < ccc b := by omega
        simp [insertMark,mid,hi,pair.1,pair.2,rev]

theorem Exchanges.invariant (h : Exchanges xs ys) : canonicalOrder xs = canonicalOrder ys := by
  induction h with
  | refl => rfl
  | swap pre a b post pair =>
    simp only [canonicalOrder,List.foldl_append,List.foldl_cons,commute pair]
  | trans _ _ l r => exact l.trans r

/-- D109 determines one output even though the order in which the
adjacent exchanges are made is not specified. -/
theorem order_exact (xs ys : List CodePoint) :
    canonicalOrder xs = ys ↔ Exchanges xs ys ∧ InOrder ys := by
  constructor
  · rintro rfl
    exact ⟨order_exchanges xs,order_inOrder xs⟩
  · rintro ⟨path,sorted⟩
    exact path.invariant.trans (order_fixed sorted)

theorem order_idempotent (xs : List CodePoint) :
    canonicalOrder (canonicalOrder xs) = canonicalOrder xs := order_fixed (order_inOrder xs)

end Ecma262.Runtime.Normalization.Proof
