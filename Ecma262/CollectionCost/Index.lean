module

public import Ecma262.CollectionCost.IndexInsert

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Index
open Collections CollectionKeys

variable {α : Type} {t : Index α} {xs : Entries α} {k : Value} {i : Nat} {v : α}

/-- A raw list witness for the result of the index, even on lists
that violate the canonical-key and uniqueness invariants. -/
def First (xs : Entries α) (q : Value) (i : Nat) (v : α) : Prop :=
  xs[i]? = some (some (q,v)) ∧
  ∀ j, j < i → ∀ w, xs[j]? ≠ some (some (q,w))

private theorem first_skip (a : Option (Value × α)) (q : Value)
    (off : ∀ w, a ≠ some (q,w)) :
    First (a::xs) q (i+1) v ↔ First xs q i v := by
  constructor
  · exact fun ⟨hit,prev⟩ => ⟨hit,fun j h => prev (j+1) (by omega)⟩
  rintro ⟨hit,prev⟩
  refine ⟨hit,fun j h => ?_⟩
  cases j with
  | zero => exact fun w e => off w (Option.some.inj e)
  | succ j => exact prev j (by omega)

private theorem first_slots (q : Value) (xs : Entries α) (offset i : Nat) :
    (slots q offset xs).head? = some (offset+i,v) ↔ First xs q i v := by
  induction xs generalizing offset i with
  | nil => simp [slots,First]
  | cons a xs ih =>
    by_cases eq : ∃ w, a = some (q,w)
    · obtain ⟨w,rfl⟩ := eq
      cases i with
      | zero => simp [slots,First]
      | succ j =>
        constructor
        · simp [slots]
        · exact fun h => False.elim (h.2 0 (Nat.succ_pos _) w rfl)
    have off := not_exists.mp eq
    have skip : slots q offset (a::xs) = slots q (offset+1) xs := by
      rcases a with _|⟨k,w⟩
      · rfl
      have h : k ≠ q := by rintro rfl; exact off w rfl
      simp [slots,h]
    rw [skip]
    cases i with
    | zero =>
      have no : ¬ First (a::xs) q 0 v := fun h => off v (Option.some.inj h.1)
      rw [iff_false_intro no,iff_false]
      intro hit
      have ge : ∀ (ys : Entries α) (j : Nat),
          (slots q j ys).head? = some (offset+0,v) → j ≤ offset := by
        intro ys j
        induction ys generalizing j with
        | nil => simp [slots]
        | cons b bs tail =>
          rcases b with _|⟨l,u⟩
          · exact fun h => Nat.le_of_succ_le (tail (j+1) h)
          simp only [slots]
          split
          · simp only [List.head?_cons,Option.some.injEq,Prod.mk.injEq]; omega
          · exact fun h => Nat.le_of_succ_le (tail (j+1) h)
      exact Nat.not_succ_le_self _ (ge _ _ hit)
    | succ j =>
      rw [first_skip a q off,show offset+j.succ = offset+1+j by omega,ih]

theorem Agrees.first (ok : t.Agrees xs) :
    (t.access k).2 = some (i,v) ↔ First xs (canon k) i v := by
  rw [access_value,ok.stored]
  simpa only [Nat.zero_add] using first_slots (v := v) (canon k) xs 0 i

theorem Agrees.observed (ok : t.Agrees xs) (valid : Valid xs) :
    (t.access k).2 = some (i,v) ↔
    ∃ u, xs[i]? = some (some (u,v)) ∧ u.sameValueZero k = true := by
  rw [ok.first]
  constructor
  · exact fun h => ⟨_,h.1,(valid.same (mem_of_slot h.1)).mpr rfl⟩
  rintro ⟨u,hit,same⟩
  obtain rfl := (valid.same (mem_of_slot hit)).mp same
  exact ⟨hit,fun j small _ prev => Nat.ne_of_lt small (valid.position prev hit)⟩

/-- The indexed point operation can replace the answer component of
a list scan while bounding the new comparison count by live size. -/
theorem refines (xs : Entries α) (k : Value) :
    ((build xs).access k).2.map Prod.snd = (probe k xs).2 ∧
    ((build xs).access k).1 ≤ ceiling (size xs) :=
  ⟨((built xs).value k).trans (answer k xs).symm,(built xs).bound k⟩

end Ecma262.CollectionCost.Index
