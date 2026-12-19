module

public import Ecma262.CollectionCost.IndexEdit
public import Ecma262.CollectionKeys.Base
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Index
open Collections Std

variable {α : Type} {xs : Entries α} {t : Index α}

def replace (next : Nat) (v : α) : Option (Bucket α) → Option (Bucket α)
  | none => some ((next,v),[])
  | some ((i,_),rest) => some ((i,v),rest)

def pop : Option (Bucket α) → Option (Bucket α)
  | none | some (_,[]) => none
  | some (_,x::xs) => some (x,xs)

/-- Insertion appends at the unoccupied end of the slot range. Updating
an existing key preserves its position and later duplicate occurrences. -/
def put (t : Index α) (k : Value) (v : α) : Nat × Index α :=
  let p := alter t.table (canon k) (replace t.next v)
  (p.1.1,⟨p.2,if p.1.2.isSome then t.next else t.next+1⟩)

def delete (t : Index α) (k : Value) : Nat × Bool × Index α :=
  let p := alter t.table (canon k) pop
  (p.1.1,p.1.2.isSome,⟨p.2,t.next⟩)

def clear (t : Index α) : Index α := ⟨∅,t.next⟩

theorem put_count (t : Index α) (k : Value) (v : α) :
    (t.put k v).1 = (t.access k).1 := by
  simp only [put,alter_read,access]

theorem delete_count (t : Index α) (k : Value) :
    (t.delete k).1 = (t.access k).1 := by
  simp only [delete,alter_read,access]

theorem put_length (xs : Entries α) (k : Value) (v : α) :
    (Collections.put k v xs).length = if has xs k then xs.length else xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold has at ih ⊢
    rcases a with _|⟨u,w⟩
    · simp only [Collections.put,lookup,List.length_cons,ih]
      split <;> rename_i hyes <;> simp [hyes]
    by_cases h : u = canon k
    · simp [Collections.put,lookup,h]
    · simp only [Collections.put,lookup,ite_eq_right h,List.length_cons,ih]
      split <;> rfl

private def overwrite (next : Nat) (v : α) : List (Nat × α) → List (Nat × α)
  | [] => [(next,v)]
  | (i,_) :: rest => (i,v) :: rest

private theorem unpack_replace (next : Nat) (v : α) (b : Option (Bucket α)) :
    unpack (replace next v b) = overwrite next v (unpack b) := by
  rcases b with _|⟨⟨i,w⟩,rest⟩ <;> rfl

private theorem unpack_pop (b : Option (Bucket α)) :
    unpack (pop b) = (unpack b).tail := by
  rcases b with _|⟨a,_|⟨x,xs⟩⟩ <;> rfl

private theorem slots_put (xs : Entries α) (i : Nat) (k q : Value) (v : α) :
    slots q i (Collections.put k v xs) =
      if canon k = q then overwrite (i+xs.length) v (slots q i xs) else slots q i xs := by
  induction xs generalizing i with
  | nil => simp [Collections.put,slots,overwrite]
  | cons a xs ih =>
    rcases a with _|⟨u,w⟩
    · simp only [Collections.put,slots,List.length_cons,ih,show i+1+xs.length = i+(xs.length+1) by omega]
    by_cases h : u = canon k
    · subst u
      by_cases e : canon k = q <;> simp [Collections.put,slots,overwrite,e]
    by_cases eq : canon k = q
    · subst q
      simp [Collections.put,slots,h,ih,show i+1+xs.length = i+(xs.length+1) by omega]
    · simp only [Collections.put,ite_eq_right h,slots,ih,ite_eq_right eq]

private theorem slots_delete (xs : Entries α) (i : Nat) (k q : Value) :
    slots q i (Collections.delete k xs).2 =
      if canon k = q then (slots q i xs).tail else slots q i xs := by
  induction xs generalizing i with
  | nil => simp [Collections.delete,slots]
  | cons a xs ih =>
    rcases a with _|⟨u,w⟩
    · exact ih (i+1)
    by_cases h : u = canon k
    · subst u
      by_cases e : canon k = q <;> simp [Collections.delete,slots,e]
    by_cases eq : canon k = q
    · subst q; simp [Collections.delete,slots,h,ih]
    · simp [Collections.delete,slots,h,ih,eq]

private theorem slots_clear (xs : Entries α) (i : Nat) (q : Value) :
    slots q i (Collections.clear xs) = [] := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => exact ih (i+1)

private theorem visited_has (ok : t.Agrees xs) (k : Value) :
    (visit (canon k) t.table.inner.inner).2.isSome = has xs k := by
  simpa only [access,Option.isSome_map] using ok.has k

theorem Agrees.put (ok : t.Agrees xs) (k : Value) (v : α) :
    (t.put k v).2.Agrees (Collections.put k v xs) := by
  constructor
  · simp only [Index.put,alter_read,visited_has ok,ok.length,put_length]
  · intro q
    simp only [Index.put,alter_table,TreeMap.getElem?_alter,cmp_eq,slots_put,Nat.zero_add]
    split
    · subst q; rw [unpack_replace,ok.stored,ok.length]
    · exact ok.stored _

theorem Agrees.add {t : Index Unit} {xs : SetData} (ok : t.Agrees xs) (k : Value) :
    (t.put k ()).2.Agrees (setAdd xs k) := by
  rw [CollectionKeys.set_add]
  exact ok.put k ()

theorem Agrees.delete (ok : t.Agrees xs) (k : Value) :
    (t.delete k).2.1 = (Collections.delete k xs).1 ∧
    (t.delete k).2.2.Agrees (Collections.delete k xs).2 := by
  refine ⟨?_,?_,?_⟩
  · simp only [Index.delete,alter_read,visited_has ok,(CollectionKeys.delete_result xs k).1]
  · exact ok.length.trans (delete_preserves_slots xs k).symm
  · intro q
    simp only [Index.delete,alter_table,TreeMap.getElem?_alter,cmp_eq,slots_delete]
    split
    · subst q; rw [unpack_pop,ok.stored]
    · exact ok.stored _

theorem Agrees.clear (ok : t.Agrees xs) : t.clear.Agrees (Collections.clear xs) := by
  constructor
  · simpa [Index.clear,Collections.clear] using ok.length
  · intro q; rw [slots_clear]; simp [Index.clear,unpack]

end Ecma262.CollectionCost.Index
