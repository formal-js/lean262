module

public import Ecma262.Runtime.Core
public import Std.Data.HashMap.Basic
import Std.Data.HashMap

@[expose] public section

namespace Ecma262.Runtime.Runner.PropertyIndex

local instance : Hashable Key where
  hash
    | .str s => hash s.val
    | .sym s => mixHash 1 (hash s.id)

abbrev Index := Std.HashMap Key Property

def add (o : Ordinary) (t : Index) (k : Key) : Index :=
  match o.own k with
  | none => t
  | some p => t.insert k p

theorem contents (o : Ordinary) (ks : List Key) (t : Index) (k : Key)
    (valid : ∀ j ∈ ks, j ∈ o.order) :
    (ks.foldl (add o) t)[k]? = if k ∈ ks then o.own k else t[k]? := by
  induction ks generalizing t with
  | nil => simp
  | cons a ks ih =>
    have present := (o.domain a).mp (valid a (.head _))
    obtain ⟨p,eq⟩ := Option.isSome_iff_exists.mp present
    rw [List.foldl_cons,ih _ (fun j mem => valid j (.tail _ mem))]
    by_cases same : k = a
    · subst a; simp [add,eq]
    · simp [add,eq,same,Std.HashMap.getElem?_insert,Ne.symm same]

def build (o : Ordinary) : Index := o.order.foldl (add o) {}

theorem exactLookup (o : Ordinary) (k : Key) : (build o)[k]? = o.own k := by
  unfold build
  rw [contents o _ _ k (fun _ mem => mem)]
  simp only [o.domain]
  cases o.own k <;> simp

/-- Replace only the property lookup function. Even key order and
descriptor attributes are bit-for-bit the existing ones. -/
def rebuild (o : Ordinary) : Ordinary :=
  let t := build o
  {o with
   own := fun k => t[k]?
   domain := by intro k; rw [o.domain,exactLookup]}

theorem same (o : Ordinary) : rebuild o = o := by
  unfold rebuild
  have eq : (fun k : Key => (build o)[k]?) = o.own := funext (exactLookup o)
  cases o
  dsimp only at eq ⊢
  congr

def pack (c : Cell) (age : Nat) : Cell :=
  if age % 32 == 0 then {c with base := rebuild c.base} else c

theorem pack_eq (c : Cell) (age : Nat) : pack c age = c := by
  unfold pack
  split <;> simp [same]

end Ecma262.Runtime.Runner.PropertyIndex
