module

public import Ecma262.CollectionCost.Counted
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost
open Collections Std

namespace Ordered

abbrev Positions (α : Type) := TreeMap Nat (Value × α)

/-- Out-of-range positions and holes are both absent from the sparse tree. -/
def Layout (p : Positions α) (xs : Entries α) : Prop :=
  ∀ i : Nat, p[i]? = xs[i]?.join

end Ordered

/-- A counted keyed collection and a second persistent index ordered by
insertion position. The draft list is used in the invariant only. -/
structure Ordered (α : Type) extends Counted α where
  positions : Ordered.Positions α
  layout : Ordered.Layout positions toCounted.view

namespace Ordered
variable {α : Type} {xs : Entries α} {p : Positions α}

def attach (s : Counted α) : Ordered α :=
  ⟨s,s.index.numbered.foldl Index.scatter ∅,by
    intro i
    apply Index.gather
    · rintro ⟨q,w⟩ mem
      exact Option.join_eq_some_iff.mpr (s.valid.numbered.mp mem)
    · cases e : s.view[i]?.join with
      | none => left; simp
      | some x =>
        obtain ⟨k,v⟩ := x
        exact .inr ⟨(k,v),s.valid.numbered.mpr (Option.join_eq_some_iff.mp e)⟩⟩

def ofEntries (xs : Entries α) := attach (Counted.ofEntries xs)

theorem attach_eq (s : Counted α) : (attach s).toCounted = s := rfl

theorem view_ofEntries (xs : Entries α) : (ofEntries xs).view = xs :=
  Store.view_ofEntries xs

/-- A proof specification enumerating occupied slots at their original
positions. Its initial offset allows reasoning about cursor suffixes. -/
def listed (offset : Nat) : Entries α → List (Nat × Value × α)
  | [] => []
  | none :: ys => listed (offset+1) ys
  | some e :: ys => (offset,e) :: listed (offset+1) ys

theorem listed_mem (xs : Entries α) (offset i : Nat) (e : Value × α) :
    (i,e) ∈ listed offset xs ↔ ∃ j, i = offset+j ∧ xs[j]? = some (some e) := by
  induction xs generalizing offset with
  | nil => simp [listed]
  | cons a ys ih =>
    have eq : (∃ j, i = offset+j ∧ (a::ys)[j]? = some (some e)) ↔
        (i = offset ∧ a = some e) ∨ (i,e) ∈ listed (offset+1) ys := by
      rw [ih]
      constructor
      · rintro ⟨_|j,rfl,h⟩
        · exact .inl ⟨rfl,Option.some.inj h⟩
        · exact .inr ⟨j,by omega,h⟩
      · rintro (⟨rfl,rfl⟩|⟨j,rfl,h⟩)
        · exact ⟨0,rfl,rfl⟩
        · exact ⟨j+1,by omega,h⟩
    rw [eq]
    cases a <;> simp [listed,eq_comm (a := e)]

theorem listed_length (xs : Entries α) (i : Nat) : (listed i xs).length = size xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a ys ih => cases a <;> simp [listed,ih,size] at *

private def before (a b : Nat × Value × α) : Prop := a.1 < b.1

private theorem listed_sorted (xs : Entries α) (i : Nat) : (listed i xs).Pairwise before := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons a ys ih =>
    cases a with
    | none => exact ih (i+1)
    | some e =>
      refine List.pairwise_cons.mpr ⟨?_,ih (i+1)⟩
      rintro ⟨j,u⟩ mem
      obtain ⟨k,rfl,_⟩ := (listed_mem ys (i+1) j u).mp mem
      change i < i+1+k
      omega

theorem Layout.list (h : Layout p xs) : p.toList = listed 0 xs := by
  have a : p.toList.Pairwise before := by
    have ord := TreeMap.ordered_keys (t := p)
    rw [← TreeMap.map_fst_toList_eq_keys,List.pairwise_map] at ord
    exact ord.imp fun smaller => Nat.compare_eq_lt.mp smaller
  have b := listed_sorted xs 0
  have neq {u v : Nat × Value × α} (lt : before u v) : u ≠ v :=
    fun eq => Nat.ne_of_lt lt (congrArg Prod.fst eq)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ ab ba => False.elim (Nat.lt_asymm ab ba)) a b
  apply (List.perm_ext_iff_of_nodup (a.imp neq) (b.imp neq)).mpr
  rintro ⟨i,e⟩
  rw [TreeMap.mem_toList_iff_getElem?_eq_some,h,Option.join_eq_some_iff,listed_mem]
  simp

theorem Layout.size_eq (h : Layout p xs) : p.size = size xs := by
  rw [← TreeMap.length_toList,h.list,listed_length]

theorem size_eq (s : Ordered α) : s.positions.size = s.live :=
  s.layout.size_eq.trans s.count.symm

end Ordered
end Ecma262.CollectionCost
