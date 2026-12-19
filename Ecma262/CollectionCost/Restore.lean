module

public import Ecma262.CollectionCost.Index
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

@[expose] public section

namespace Ecma262.CollectionCost.Index
open Collections Std
set_option maxHeartbeats 1600000

variable {α : Type} {t : Index α} {xs : Entries α} {k : Value} {i : Nat} {v : α}

theorem slots_member (q : Value) (xs : Entries α) (offset i : Nat) (v : α) :
    (i,v) ∈ slots q offset xs ↔
      ∃ j, i = offset + j ∧ xs[j]? = some (some (q,v)) := by
  induction xs generalizing offset with
  | nil => simp [slots]
  | cons hd xs ih =>
    have split : (∃ j, i = offset + j ∧ (hd::xs)[j]? = some (some (q,v))) ↔
        (i = offset ∧ hd = some (q,v)) ∨ (i,v) ∈ slots q (offset+1) xs := by
      rw [ih]
      constructor
      · rintro ⟨_|j,rfl,h⟩
        · exact .inl ⟨rfl,Option.some.inj h⟩
        · exact .inr ⟨j,by omega,h⟩
      · rintro (⟨rfl,rfl⟩|⟨j,rfl,h⟩)
        · exact ⟨0,rfl,rfl⟩
        · exact ⟨j+1,by omega,h⟩
    rw [split]
    rcases hd with _|⟨u,w⟩
    · simp [slots]
    by_cases same : u = q <;> simp [slots,same,eq_comm (a := v)]

/-- Flattening is by storage order first. Slot numbers recover insertion
order even for noncanonical or duplicate input and after deletion. -/
def numbered (t : Index α) : List (Nat × (Value × α)) :=
  t.table.toList.flatMap fun (key,bucket) =>
    (unpack (some bucket)).map fun (n,value) => (n,key,value)

theorem Agrees.numbered (ok : t.Agrees xs) :
    (i,k,v) ∈ t.numbered ↔ xs[i]? = some (some (k,v)) := by
  have mem : (i,k,v) ∈ t.numbered ↔ (i,v) ∈ unpack t.table[k]? := by
    unfold Index.numbered
    constructor
    · intro present
      obtain ⟨⟨q,b⟩,stored,found⟩ := List.mem_flatMap.mp present
      obtain ⟨⟨n,w⟩,entry,eq⟩ := List.mem_map.mp found
      cases eq
      rw [TreeMap.mem_toList_iff_getElem?_eq_some.mp stored]
      exact entry
    · intro present
      cases eq : t.table[k]? with
      | none => simp [eq,unpack] at present
      | some b =>
        rw [eq] at present
        exact List.mem_flatMap.mpr ⟨(k,b),TreeMap.mem_toList_iff_getElem?_eq_some.mpr eq,
          List.mem_map.mpr ⟨(i,v),present,rfl⟩⟩
  rw [mem,ok.stored,slots_member]
  simp

def scatter (m : TreeMap Nat β) (x : Nat × β) := m.insert x.1 x.2

theorem gather {m : TreeMap Nat β} {items : List (Nat × β)} (i : Nat)
    (v : Option β) (only : ∀ w, (i,w) ∈ items → v = some w)
    (source : m[i]? = v ∨ ∃ w, (i,w) ∈ items) :
    (items.foldl scatter m)[i]? = v := by
  induction items generalizing m with
  | nil => simpa using source
  | cons x xs ih =>
    apply ih (fun w hw => only w (.tail _ hw))
    obtain ⟨j,y⟩ := x
    by_cases eq : j = i
    · subst j
      left
      simp [scatter,only y (.head _)]
    · simpa [scatter,TreeMap.getElem?_insert,eq,Ne.symm eq] using source

/-- Materialize holes and insertion order for the draft iterator and for
full state comparisons. Point accesses do not call this operation. -/
def restore (t : Index α) : Entries α :=
  let positions := t.numbered.foldl scatter (∅ : TreeMap Nat (Value × α))
  (List.range t.next).map (fun i => positions[i]?)

theorem Agrees.restore (ok : t.Agrees xs) : t.restore = xs := by
  apply List.ext_getElem
  · simp [Index.restore,ok.length]
  intro i _ h
  simp only [Index.restore,List.getElem_map,List.getElem_range]
  apply gather
  · rintro ⟨q,w⟩ mem
    have hit := ok.numbered.mp mem
    rw [List.getElem?_eq_getElem h] at hit
    exact Option.some.inj hit
  · cases found : xs[i] with
    | none => left; simp
    | some p =>
      obtain ⟨q,w⟩ := p
      right
      exact ⟨(q,w),ok.numbered.mpr (by rw [List.getElem?_eq_getElem h,found])⟩

theorem restore_build (xs : Entries α) : (build xs).restore = xs := (built xs).restore

theorem Agrees.unique (a : t.Agrees xs) (b : t.Agrees ys) : xs = ys :=
  a.restore.symm.trans b.restore

theorem Agrees.next (ok : t.Agrees xs) (i : Cursor) :
    Collections.next t.restore i = Collections.next xs i := by rw [ok.restore]

end Ecma262.CollectionCost.Index
