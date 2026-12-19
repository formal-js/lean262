module

public import Ecma262.Runtime.Iterator
public import Ecma262.CollectionCost.StorageOps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Collections Ecma262.Runtime

/-- A key maps to the reverse of its group. Each new item is added in
constant list time, including when every item has the same key. -/
abbrev Buckets := Storage (List Value)
abbrev Output := Groups Value

def empty : Buckets := .load []

def accept (s : Buckets) (k item : Value) : Buckets :=
  s.put k (item :: (s.read k).getD [])

def unpack : Entries (List Value) → Output
  | [] => []
  | none :: rest => unpack rest
  | some (k,rev) :: rest => (k,rev.reverse) :: unpack rest

/-- Traverse the position tree once in insertion order. No key search,
full slot materialization or incremental append is needed in this pass. -/
def ordered (s : Ordered (List Value)) : Output :=
  s.positions.toList.map (fun (_,k,rev) => (k,rev.reverse))

private theorem listed (xs : Entries (List Value)) (i : Nat) :
    (Ordered.listed i xs).map (fun (_,k,rev) => (k,rev.reverse)) = unpack xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _|⟨k,vs⟩
    · exact ih (i+1)
    · exact congrArg ((k,vs.reverse) :: ·) (ih (i+1))

theorem ordered_eq (s : Ordered (List Value)) : ordered s = unpack s.view := by
  rw [ordered,s.layout.list,listed]

def finish : Buckets → Output := Storage.use ordered unpack ordered_eq

theorem finish_eq (s : Buckets) : finish s = unpack s.view := Storage.use_eq ..
theorem finish_empty : finish empty = [] := by rw [finish_eq]; rfl

private theorem unpack_put (xs : Entries (List Value)) (k item : Value) :
    unpack (put k (item :: (lookup k xs).getD []) xs) =
      addToGroup (canon k) item (unpack xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _|⟨q,vs⟩
    · exact ih
    by_cases same : q = canon k
    · subst q; simp [lookup,put,unpack,addToGroup]
    · simp only [lookup,put,ite_eq_right same,unpack,addToGroup,ite_eq_right (Ne.symm same),ih]

theorem finish_accept (s : Buckets) (k item : Value) :
    finish (accept s k item) = addToGroup (canon k) item (finish s) := by
  rw [finish_eq,accept,Storage.put_eq,Storage.read_eq,Storage.view_load,unpack_put,finish_eq]

/-- Exact correspondence for every finite callback result / item trace.
This also applies to a suffix after processing any preceding history. -/
theorem accumulate (input : List (Value × Value)) (s : Buckets) :
    finish (input.foldl (fun b x => accept b x.1 x.2) s) =
      input.foldl (fun gs x => addToGroup (canon x.1) x.2 gs) (finish s) := by
  induction input generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih,finish_accept]

theorem accept_bound (s : Ordered (List Value)) (k v : Value) :
    (s.index.access k).1 + (s.update k (v :: (s.read k).getD [])).1 ≤
      3 * Index.ceiling s.live := by
  have one := s.access_bound k
  have two := s.update_bound k (v :: (s.read k).getD [])
  omega

end Ecma262.CollectionCost.Grouping
