module

public import Ecma262.CollectionCost.OrderedReserve

@[expose] public section

namespace Ecma262.CollectionCost
open Collections

/- A slot is identified by the precise specification list, including
every hole. The raw constructor permits definitional reduction in proofs.
Compiled creation instead installs the balanced indexes. The quotient
identifies representations only after proving equality of the full lists. -/
inductive Representation (α : Type) where
  | raw (xs : Entries α)
  | indexed (s : Ordered α)

variable {α β : Type}

def Representation.view : Representation α → Entries α
  | .raw xs => xs
  | .indexed s => s.view

def Representation.tree : Representation α → Ordered α
  | .raw xs => Ordered.ofEntries xs
  | .indexed s => s

theorem Representation.exact (r : Representation α) : r.tree.view = r.view := by
  cases r with
  | raw xs => exact Ordered.view_ofEntries xs
  | indexed => rfl

def Storage (α : Type) := Quot (fun x y : Representation α => x.view = y.view)

namespace Storage

def view : Storage α → Entries α := Quot.lift Representation.view (fun _ _ h => h)
def load (xs : Entries α) : Storage α := Quot.mk _ (.raw xs)
def store (s : Ordered α) : Storage α := Quot.mk _ (.indexed s)
def build (xs : Entries α) : Storage α := store (Ordered.ofEntries xs)

theorem view_load (xs : Entries α) : (load xs).view = xs := rfl
theorem view_store (s : Ordered α) : (store s).view = s.view := rfl

theorem ext {x y : Storage α} (h : x.view = y.view) : x = y := by
  induction x using Quot.inductionOn
  induction y using Quot.inductionOn
  exact Quot.sound h

theorem load_view (s : Storage α) : load s.view = s := ext rfl

@[csimp] theorem load_eq : @load = @build := by
  funext α xs
  exact ext (Ordered.view_ofEntries xs).symm

/-- Lift any certified implementation that does not observe tree shape. -/
def use (f : Ordered α → β) (spec : Entries α → β)
    (agree : ∀ s, f s = spec s.view) : Storage α → β :=
  Quot.lift (fun r : Representation α => f r.tree) (by
    intro a b h
    change a.view = b.view at h
    rw [agree,agree,a.exact,b.exact,h])

theorem use_eq (f : Ordered α → β) (spec : Entries α → β)
    (agree : ∀ s, f s = spec s.view) (x : Storage α) :
    use f spec agree x = spec x.view := by
  induction x using Quot.inductionOn with
  | _ r =>
    change f r.tree = spec r.view
    rw [agree,r.exact]

end Storage
end Ecma262.CollectionCost
