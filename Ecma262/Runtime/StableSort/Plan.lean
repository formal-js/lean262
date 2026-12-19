module

public import Ecma262.Runtime.StableSort.Order

@[expose] public section

namespace Ecma262.Runtime.StableSort
open Ecma262.Runtime.Sort

/-- Finite comparison decision trees. Each question names two original
positions. A continuation consumes a Number only after the runtime has
executed the comparison and all its effects. -/
inductive Plan (n : Nat) (α : Type) where
  | done (x : α)
  | ask (i j : Fin n) (next : Number → Plan n α)

namespace Plan

def bind (p : Plan n α) (k : α → Plan n β) : Plan n β :=
  match p with
  | .done x => k x
  | .ask i j next => .ask i j (fun v => (next v).bind k)

def eval (comp : Matrix n) : Plan n α → α
  | .done x => x
  | .ask i j next => (next (comp i j)).eval comp

theorem eval_bind (comp : Matrix n) (p : Plan n α) (k : α → Plan n β) :
    (p.bind k).eval comp = (k (p.eval comp)).eval comp := by
  induction p with
  | done => rfl
  | ask i j next ih => exact ih (comp i j)

def feed : Plan n α → Number → Plan n α
  | .done x, _ => .done x
  | .ask _ _ next, v => next v

/-- History is most-recent-first. Reconstruction consumes the oldest
answer first and never re-executes a comparator. -/
def replay (p : Plan n α) : List (Event n) → Plan n α
  | [] => p
  | ev :: history => (p.replay history).feed ev.result.number

def Bounded : Plan n α → Nat → Prop
  | .done _, _ => True
  | .ask .., 0 => False
  | .ask _ _ next, m+1 => ∀ v, Bounded (next v) m

theorem Bounded.weaken {p : Plan n α} (hp : p.Bounded m) (le : m ≤ k) :
    p.Bounded k := by
  induction p generalizing m k with
  | done => trivial
  | ask i j next ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      cases k with
      | zero => omega
      | succ k => exact fun v => ih v (hp v) (by omega)

theorem Bounded.bind {p : Plan n α} {k : α → Plan n β} (hp : p.Bounded a)
    (hk : ∀ x, (k x).Bounded b) : (p.bind k).Bounded (a+b) := by
  induction p generalizing a with
  | done x => exact (hk x).weaken (by omega)
  | ask i j next ih =>
    cases a with
    | zero => contradiction
    | succ a =>
      rw [Nat.succ_add]
      exact fun v => ih v (hp v)

theorem Bounded.replay {p : Plan n α} (hp : p.Bounded m) (history : List (Event n)) :
    (p.replay history).Bounded (m - history.length) := by
  induction history with
  | nil => exact hp
  | cons ev hist ih =>
    rw [Plan.replay,List.length_cons,← Nat.sub_sub]
    generalize eq : Plan.replay p hist = q at *
    generalize m - hist.length = k at *
    cases q with
    | done => trivial
    | ask i j next =>
      cases k with
      | zero => contradiction
      | succ k => exact ih ev.result.number

end Plan

abbrev Rearrangement (xs : List (Fin n)) := { ys : List (Fin n) // ys.Perm xs }

/-- Process suffixes first. Pass only elements strictly smaller than
the pending element. A tie leaves the earlier occurrence in front. -/
def insert (i : Fin n) : (xs : List (Fin n)) → Plan n (Rearrangement (i::xs))
  | [] => .done ⟨[i],.refl _⟩
  | j :: xs => .ask j i fun response =>
    if response.lessThan .zero = some true then
      (insert i xs).bind fun rest =>
        .done ⟨j :: rest.val,(rest.property.cons j).trans (.swap i j xs)⟩
    else .done ⟨i :: j :: xs,.refl _⟩

def sort : (xs : List (Fin n)) → Plan n (Rearrangement xs)
  | [] => .done ⟨[],.refl _⟩
  | i :: xs =>
    (sort xs).bind fun tail =>
      (insert i tail.val).bind fun result =>
        .done ⟨result.val,result.property.trans (tail.property.cons i)⟩

theorem insert_bounded (i : Fin n) (xs : List (Fin n)) :
    (insert i xs).Bounded xs.length := by
  induction xs with
  | nil => trivial
  | cons j xs ih =>
    rw [insert,List.length_cons,Plan.Bounded]
    intro response
    split
    · exact Plan.Bounded.bind (b := 0) ih (fun _ => trivial)
    · trivial

/-- Worst-case count of actual comparisons. No artificial stopping
bound is imposed on the program. -/
def comparisons : Nat → Nat
  | 0 => 0
  | n+1 => comparisons n + n

theorem twice_comparisons (n : Nat) : 2 * comparisons n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [comparisons,Nat.mul_add,ih,Nat.succ_sub_one,Nat.succ_mul n n]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.succ_sub_one,Nat.mul_succ (n+1) n]
      omega

theorem sort_bounded (xs : List (Fin n)) : (sort xs).Bounded (comparisons xs.length) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    rw [sort,List.length_cons,comparisons]
    apply Plan.Bounded.bind ih
    intro tail
    rw [← tail.property.length_eq]
    exact Plan.Bounded.bind (b := 0) (insert_bounded _ _) (fun _ => trivial)

end Ecma262.Runtime.StableSort
