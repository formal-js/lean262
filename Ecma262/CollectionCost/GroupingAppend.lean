module

public import Ecma262.CollectionCost.StorageOps
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Collections Std

variable {α : Type}

/-- The group output algorithm appends a map record unconditionally. Even
on unexpected data, do not overwrite an earlier slot for the same key. -/
def push (i : Nat) (v : α) : Option (Index.Bucket α) → Option (Index.Bucket α)
  | none => some ((i,v),[])
  | some (first,later) => some (first,later ++ [(i,v)])

theorem unpack_push (i : Nat) (v : α) (b : Option (Index.Bucket α)) :
    Index.unpack (push i v b) = Index.unpack b ++ [(i,v)] := by
  rcases b with _|⟨a,l⟩ <;> rfl

theorem slots_append (xs : Entries α) (i : Nat) (k q : Value) (v : α) :
    Index.slots q i (xs ++ [some (k,v)]) =
      Index.slots q i xs ++ if k = q then [(i + xs.length,v)] else [] := by
  induction xs generalizing i with
  | nil => simp [Index.slots]
  | cons x xs ih =>
    have shift : i + 1 + xs.length = i + (xs.length + 1) := by omega
    rcases x with _|⟨u,w⟩
    · simp only [List.cons_append,Index.slots,List.length_cons,ih,shift]
    · by_cases same : u = q <;>
        simp [Index.slots,List.length_cons,same,ih,shift]

def extend (t : Index α) (k : Value) (v : α) : Nat × Index α :=
  let p := Index.alter t.table k (push t.next v)
  (p.1.1,⟨p.2,t.next+1⟩)

theorem extend_ok {t : Index α} {xs : Entries α} (ok : t.Agrees xs) (k : Value) (v : α) :
    (extend t k v).2.Agrees (xs ++ [some (k,v)]) := by
  constructor
  · simp [extend,ok.length]
  · intro q
    simp only [extend,Index.alter_table,TreeMap.getElem?_alter,Index.cmp_eq,
      slots_append,Nat.zero_add]
    split
    · subst q; rw [unpack_push,ok.stored,ok.length]
    · simp [ok.stored]

def append (s : Ordered α) (k : Value) (v : α) : Nat × Ordered α :=
  let a := extend s.index k v
  let b := Ordered.patch s.positions s.index.next (some (k,v))
  let base := Store.checked a.2 (extend_ok s.indexed k v)
  let counted : Counted α := ⟨base,s.live+1,by
    rw [Store.view_checked,s.count]; simp [size]⟩
  (a.1+b.1,⟨counted,b.2,by
    change Ordered.Layout (Ordered.patch _ s.index.next _).2
      (Store.checked _ (extend_ok s.indexed k v)).view
    rw [Store.view_checked,s.indexed.length]
    exact s.layout.append (k,v)⟩)

theorem append_view (s : Ordered α) (k : Value) (v : α) :
    (append s k v).2.view = s.view ++ [some (k,v)] :=
  (extend_ok s.indexed k v).restore

theorem append_bound (s : Ordered α) (k : Value) (v : α) (canonical : canon k = k) :
    (append s k v).1 ≤ 2 * Index.ceiling s.live := by
  have key : (extend s.index k v).1 = (s.index.access k).1 := by
    simp only [extend,Index.alter_read,Index.access,canonical]
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq key) (s.access_bound k)) (s.patch_bound _ _)

/-- The abstract result is identified by its exact list of slots. The
implementation updates the two indexes directly. -/
def appendRecord (s : Storage α) (k : Value) (v : α) : Storage α :=
  Storage.use (fun t => .store (append t k v).2) (fun xs => .load (xs ++ [some (k,v)]))
    (fun t => Storage.ext (append_view t k v)) s

theorem appendRecord_eq (s : Storage α) (k : Value) (v : α) :
    appendRecord s k v = .load (s.view ++ [some (k,v)]) := Storage.use_eq ..

end Ecma262.CollectionCost.Grouping
