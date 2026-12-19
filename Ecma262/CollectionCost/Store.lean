module

public import Ecma262.CollectionCost.Restore

@[expose] public section

namespace Ecma262.CollectionCost
open Collections

/-- The only executable field is a balanced tree with the next slot
number. No backing list is rebuilt during point reads or updates. -/
structure Store (α : Type) where
  index : Index α
  valid : index.Agrees index.restore

namespace Store
variable {α : Type} {t : Index α} {xs : Entries α}

def checked (t : Index α) (ok : t.Agrees xs) : Store α :=
  ⟨t,by rw [ok.restore]; exact ok⟩

def view (s : Store α) := s.index.restore
def ofEntries (xs : Entries α) : Store α := checked _ (Index.built xs)

def read (s : Store α) (k : Value) : Option α :=
  (s.index.access k).2.map Prod.snd

def has (s : Store α) (k : Value) : Bool := (s.index.access k).2.isSome
def get (s : Store Value) (k : Value) : Value := (s.read k).getD .undefined

def put (s : Store α) (k : Value) (v : α) : Store α :=
  checked _ (s.valid.put k v)

def remove (s : Store α) (k : Value) : Bool × Store α :=
  let op := s.index.delete k
  (op.2.1, checked op.2.2 (s.valid.delete k).2)

def eraseAll (s : Store α) : Store α := checked _ s.valid.clear

def reserve (s : Store Value) (k v : Value) : Value × Store Value :=
  let op := s.index.getOrInsert k v
  (op.2.1, checked op.2.2 (s.valid.getOrInsert k v).2)

theorem view_checked (ok : t.Agrees xs) : (checked t ok).view = xs := ok.restore
theorem view_ofEntries (xs : Entries α) : (ofEntries xs).view = xs := Index.restore_build _
theorem read_eq (s : Store α) (k : Value) : s.read k = lookup k s.view := s.valid.value k
theorem get_eq (s : Store Value) (k : Value) : s.get k = mapGet s.view k := s.valid.mapGet k
theorem has_eq (s : Store α) (k : Value) : s.has k = Collections.has s.view k := s.valid.has k
theorem setHas_eq (s : Store Unit) (k : Value) : s.has k = setHas s.view k := s.valid.setHas k
theorem put_eq (s : Store α) (k : Value) (v : α) :
    (s.put k v).view = Collections.put k v s.view := (s.valid.put k v).restore

theorem add_eq (s : Store Unit) (k : Value) :
    (s.put k ()).view = setAdd s.view k := (s.valid.add k).restore

theorem remove_eq (s : Store α) (k : Value) :
    ((s.remove k).1,(s.remove k).2.view) = Collections.delete k s.view :=
  Prod.ext (s.valid.delete k).1 (s.valid.delete k).2.restore

theorem reserve_eq (s : Store Value) (k v : Value) :
    ((s.reserve k v).1,(s.reserve k v).2.view) = getOrInsert s.view k v :=
  Prod.ext (s.valid.getOrInsert k v).1 (s.valid.getOrInsert k v).2.restore

theorem eraseAll_eq (s : Store α) :
    s.eraseAll.view = Collections.clear s.view := s.valid.clear.restore

end Store
end Ecma262.CollectionCost
