module

import Std.Data.TreeMap.Lemmas
public import Ecma262.CollectionCost.Scan
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

@[expose] public section

namespace Ecma262.CollectionCost
open Collections Std

namespace Index

attribute [local instance] lexOrd

/-- A storage order, independent of JavaScript's relational operators. The
string field reuses the exact UTF-16 units, including lone surrogates. -/
abbrev Code := Nat × Nat × Int × Units

def numeric : Number → Nat × Int × Units
  | .nan => (0,0,[])
  | .inf false => (1,0,[])
  | .inf true => (2,0,[])
  | .finite false m => (3,m.val,[])
  | .finite true m => (4,m.val,[])

def code : Value → Code
  | .undefined => (0,0,0,[])
  | .null => (1,0,0,[])
  | .boolean b => (2,b.toNat,0,[])
  | .string s => (3,0,0,s.val)
  | .symbol s => (4,s.id,0,[])
  | .number n => (5,numeric n)
  | .bigint z => (6,0,z,[])
  | .object o => (7,o.id,0,[])

theorem numeric_eq {x y : Number} : numeric x = numeric y ↔ x = y := by
  rcases x with _|(_|_)|⟨(_|_),m⟩ <;> rcases y with _|(_|_)|⟨(_|_),n⟩
  all_goals simp [numeric] <;> exact ⟨fun h => Fin.ext (Int.ofNat_inj.mp h), fun h => h ▸ rfl⟩

theorem code_eq {x y : Value} : code x = code y ↔ x = y := by
  cases x <;> cases y <;> simp [code,numeric_eq]
  all_goals first
    | rename_i a b; cases a <;> cases b <;> decide
    | exact ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩
    | exact ⟨fun h => congrArg SymbolId.mk h, fun h => congrArg SymbolId.id h⟩
    | exact ⟨fun h => congrArg ObjectId.mk h, fun h => congrArg ObjectId.id h⟩

def cmp := compareOn code

instance : TransCmp cmp := inferInstanceAs (TransCmp (compareOn code))

theorem cmp_eq {x y : Value} : cmp x y = .eq ↔ x = y :=
  LawfulEqOrd.compare_eq_iff_eq.trans code_eq

instance : LawfulEqCmp cmp where
  compare_self := cmp_eq.mpr rfl
  eq_of_compare := cmp_eq.mp

/-- First matching slot and the later matches in slot order. The latter
are usually absent, but deletion on an arbitrary draft list can expose one. -/
abbrev Bucket (α : Type) := (Nat × α) × List (Nat × α)
abbrev Table (α : Type) := TreeMap Value (Bucket α) cmp

end Index

/-- Retain the next append position even after deletion and clear.
The tree is independent of the list used to specify observable order. -/
structure Index (α : Type) where
  table : Index.Table α
  next : Nat

namespace Index

variable {α : Type}

def unpack : Option (Bucket α) → List (Nat × α)
  | none => []
  | some (head,tail) => head :: tail

theorem unpack_inj {x y : Option (Bucket α)} (h : unpack x = unpack y) : x = y := by
  rcases x with _|⟨a,as⟩ <;> rcases y with _|⟨b,bs⟩ <;> simp_all [unpack]

/-- This predicate uses exact stored-key equality. Canonicalization is
performed at the query boundary, not by reinterpreting the input list. -/
def slots (q : Value) (i : Nat) : Entries α → List (Nat × α)
  | [] => []
  | none :: xs => slots q (i+1) xs
  | some (k,v) :: xs =>
    if k = q then (i,v) :: slots q (i+1) xs else slots q (i+1) xs

def buildFrom (i : Nat) : Entries α → Table α
  | [] => ∅
  | none :: xs => buildFrom (i+1) xs
  | some (k,v) :: xs =>
    let t := buildFrom (i+1) xs
    t.insert k ((i,v),unpack t[k]?)

def build (xs : Entries α) : Index α := ⟨buildFrom 0 xs,xs.length⟩

structure Agrees (t : Index α) (xs : Entries α) : Prop where
  length : t.next = xs.length
  stored : ∀ q, unpack t.table[q]? = slots q 0 xs

theorem build_stored (xs : Entries α) (i : Nat) (q : Value) :
    unpack (buildFrom i xs)[q]? = slots q i xs := by
  induction xs generalizing i with
  | nil => simp [buildFrom,slots,unpack]
  | cons a xs ih =>
    rcases a with _|⟨k,v⟩
    · simpa only [buildFrom,slots] using ih (i+1)
    by_cases h : k = q
    · subst k; simp [buildFrom,slots,ih]; rfl
    · simp [buildFrom,slots,TreeMap.getElem?_insert,h,ih]

theorem built (xs : Entries α) : (build xs).Agrees xs :=
  ⟨rfl,build_stored xs 0⟩

theorem size_build (xs : Entries α) (i : Nat) : (buildFrom i xs).size ≤ size xs := by
  induction xs generalizing i with
  | nil => simp [buildFrom,size]
  | cons a xs ih =>
    rcases a with _|⟨k,v⟩
    · simpa [size,buildFrom] using ih (i+1)
    simp only [buildFrom]
    apply Nat.le_trans TreeMap.size_insert_le
    simpa [size] using Nat.add_le_add_right (ih (i+1)) 1

theorem Agrees.size_le {t : Index α} {xs : Entries α} (ok : t.Agrees xs) :
    t.table.size ≤ size xs := by
  have equiv : t.table.Equiv (buildFrom 0 xs) :=
    TreeMap.Equiv.of_forall_constGet?_eq fun q =>
      unpack_inj ((ok.stored q).trans (build_stored xs 0 q).symm)
  rw [equiv.size_eq]
  exact size_build xs 0

end Index
end Ecma262.CollectionCost
