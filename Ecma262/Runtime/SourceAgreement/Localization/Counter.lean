module

public import Ecma262.Runtime.SourceAgreement.Localization.Active

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Counter
open Grammar Nesting Categories Enclosure

/-- Keep only question marks and colons at the starting delimiter
depth, rejecting an unmatched colon or a template continuation token.
Neither the optional chaining operator nor nullish coalescing has the
same spelling as the single question mark. -/
def step (d : Int) (k : Nat) (v : Categories.Kind) : Option Nat :=
  if d ≠ 0 then some k else
  if v = .templateMiddle ∨ v = .templateTail then none else
  if v = .exact [63] then some (k+1) else
  if v = .exact [58] then (if k = 0 then none else some (k-1)) else
  some k

def label (t : Token) := kind (t.text.map Fin.val)

def walk (d : Int) (k : Nat) : Stream → Option Nat
  | [] => some k
  | t :: ts => (step d k (label t)).bind fun n => walk (d+(stamp t).1) n ts

theorem append (d : Int) (k : Nat) (xs ys : Stream) :
    walk d k (xs ++ ys) = (walk d k xs).bind (fun n => walk (d+depth xs) n ys) := by
  induction xs generalizing d k with
  | nil => simp [walk,depth]
  | cons t ts ih =>
    rw [List.cons_append,walk,walk,cons,←Int.add_assoc]
    cases step d k (label t)
    · rfl
    · exact ih _ _

theorem more (h : step d k v = some m) (n : Nat) :
    step d (k+n) v = some (m+n) := by
  unfold step at h ⊢
  split at h
  · rename_i e; simp [e] at h ⊢;omega
  · rename_i e; simp only [e,ite_false] at *
    split at h
    · contradiction
    · rename_i no; rw [ite_eq_right no]
      split at h
      · rename_i yes; rw [ite_eq_left yes]
        simp only [Option.some.injEq] at *;omega
      · rename_i ne; rw [ite_eq_right ne]
        split at h
        · rename_i yes; rw [ite_eq_left yes]
          split at h
          · contradiction
          · rw [ite_eq_right (by omega)]
            simp only [Option.some.injEq] at *;omega
        · rename_i notColon;rw [ite_eq_right notColon,Option.some.inj h]

theorem shift (h : walk d k ts = some m) (n : Nat) : walk d (k+n) ts = some (m+n) := by
  induction ts generalizing d k with
  | nil => cases h;rfl
  | cons t ts ih =>
    rw [walk] at h ⊢
    cases e : step d k (label t) with
    | none => rw [e] at h;contradiction
    | some value =>
      rw [e] at h
      rw [more e n]
      exact ih h

theorem nested (h : Nonnegative ts) (positive : 0 < d) (k : Nat) : walk d k ts = some k := by
  have aux (xs : Stream) (ok : ∀ a t b, xs = a ++ t :: b → 0 < d + depth a) :
      walk d k xs = some k := by
    clear h positive
    induction xs generalizing d with
    | nil => rfl
    | cons x xs ih =>
      have ne : d ≠ 0 := by
        have pos := ok [] x xs rfl
        simp [depth] at pos;omega
      rw [walk,step,ite_eq_left ne]
      apply ih
      intro a t b eq
      have p := ok (x :: a) t b (by rw [eq];rfl)
      rw [cons,←Int.add_assoc] at p
      exact p
  exact aux ts (fun a t b eq => by have p := h a t b eq;omega)

end Ecma262.Runtime.SourceAgreement.Localization.Counter
