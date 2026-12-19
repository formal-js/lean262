module

public import Ecma262.CollectionCost.Storage

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Storage
open Collections
variable {α β : Type}

/-- An update is observed through the entire returned value and every
entry, including the positions of deleted keys. -/
private def result (f : Ordered α → β × Ordered α) (spec : Entries α → β × Entries α)
    (law : ∀ s, ((f s).1,(f s).2.view) = spec s.view) : Storage α → β × Storage α :=
  use (fun s => ((f s).1,store (f s).2)) (fun xs => ((spec xs).1,load (spec xs).2))
    (by intro s; rw [←law]; exact Prod.ext rfl (ext rfl))

private theorem result_eq (f : Ordered α → β × Ordered α) (spec : Entries α → β × Entries α)
    (law : ∀ s, ((f s).1,(f s).2.view) = spec s.view) (x : Storage α) :
    result f spec law x = ((spec x.view).1,load (spec x.view).2) :=
  use_eq ..

def read (x : Storage α) (k : Value) :=
  use (fun s => s.read k) (lookup k) (fun s => s.toStore.read_eq k) x
def has (x : Storage α) (k : Value) :=
  use (fun s => s.has k) (fun xs => Collections.has xs k) (fun s => s.toStore.has_eq k) x
def live (x : Storage α) := use (fun s => s.live) size (fun s => s.count) x
def next (x : Storage α) (c : Cursor) :=
  use (fun s => s.next c) (fun xs => Collections.next xs c) (fun s => s.next_eq c) x
def put (x : Storage α) (k : Value) (v : α) : Storage α :=
  use (fun s => store (s.put k v)) (fun xs => load (Collections.put k v xs))
    (fun s => ext (s.put_eq k v)) x
def clear (x : Storage α) : Storage α :=
  use (fun s => store s.clear) (fun xs => load (Collections.clear xs))
    (fun s => ext s.clear_eq) x
def remove (x : Storage α) (k : Value) : Bool × Storage α :=
  result (fun s => s.remove k) (Collections.delete k) (fun s => s.remove_eq k) x
def reserve (x : Storage Value) (k v : Value) : Value × Storage Value :=
  result (fun s => s.reserve k v) (fun xs => getOrInsert xs k v) (fun s => s.reserve_eq k v) x

theorem read_eq (x : Storage α) (k : Value) : x.read k = lookup k x.view := use_eq ..
theorem has_eq (x : Storage α) (k : Value) : x.has k = Collections.has x.view k := use_eq ..
theorem live_eq (x : Storage α) : x.live = size x.view := use_eq ..
theorem next_eq (x : Storage α) (c : Cursor) : x.next c = Collections.next x.view c := use_eq ..
theorem put_eq (x : Storage α) (k : Value) (v : α) :
    x.put k v = load (Collections.put k v x.view) := use_eq ..
theorem clear_eq (x : Storage α) : x.clear = load (Collections.clear x.view) := use_eq ..
theorem remove_eq (x : Storage α) (k : Value) :
    x.remove k = ((Collections.delete k x.view).1,load (Collections.delete k x.view).2) :=
  result_eq ..
theorem reserve_eq (x : Storage Value) (k v : Value) :
    x.reserve k v = ((getOrInsert x.view k v).1,load (getOrInsert x.view k v).2) :=
  result_eq ..

end Ecma262.CollectionCost.Storage
