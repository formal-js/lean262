module

public import Ecma262.CollectionCost.IndexUpdates
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Index
open Collections Std

variable {α : Type} {t : Index α} {xs : Entries α}

private def reserve (next : Nat) (v : α) : Option (Bucket α) → Option (Bucket α)
  | none => some ((next,v),[])
  | some entry => some entry

def getOrInsert (t : Index α) (k : Value) (v : α) : Nat × α × Index α :=
  let p := alter t.table (canon k) (reserve t.next v)
  (p.1.1,(p.1.2.map (fun b => b.1.2)).getD v,⟨p.2,if p.1.2.isSome then t.next else t.next+1⟩)

theorem insert_count (t : Index α) (k : Value) (v : α) :
    (t.getOrInsert k v).1 = (t.access k).1 := by
  simp only [getOrInsert,alter_read,access]

theorem Agrees.insert (ok : t.Agrees xs) (k : Value) (v : α) :
    (t.getOrInsert k v).2.1 = (lookup k xs).getD v ∧
    (t.getOrInsert k v).2.2.Agrees (if Collections.has xs k then xs else Collections.put k v xs) := by
  have read : (visit (canon k) t.table.inner.inner).2 = t.table[canon k]? :=
    visit_value _ _
  have present : Collections.has xs k = t.table[canon k]?.isSome := by
    simp only [← ok.has,access,read,Option.isSome_map]
  constructor
  · rw [← ok.value]
    simp only [getOrInsert,alter_read,access,read,Option.map_map]
    rfl
  rw [present]
  cases he : t.table[canon k]? with
  | none =>
    have next := ok.put k v
    constructor
    · simpa only [Index.put,getOrInsert,alter_read,read,he,Option.isSome_none,
        Bool.false_eq_true,ite_false] using next.length
    · intro q
      simpa only [Index.put,getOrInsert,alter_table,TreeMap.getElem?_alter,he,
        reserve,replace,Option.isSome_none,Bool.false_eq_true,ite_false] using next.stored q
  | some b =>
    simp only [Option.isSome_some,ite_true]
    constructor
    · simpa only [getOrInsert,alter_read,read,he,Option.isSome_some,ite_true] using ok.length
    · intro q
      simp only [getOrInsert,alter_table,TreeMap.getElem?_alter,cmp_eq,he,reserve]
      split
      · subst q; rw [← he,ok.stored]
      · exact ok.stored q

theorem Agrees.getOrInsert {t : Index Value} {xs : MapData} (ok : t.Agrees xs)
    (k v : Value) :
    (t.getOrInsert k v).2.1 = (Collections.getOrInsert xs k v).1 ∧
    (t.getOrInsert k v).2.2.Agrees (Collections.getOrInsert xs k v).2 := by
  have spec := ok.insert k v
  cases h : lookup k xs with
  | none =>
    simp only [Collections.getOrInsert,h,Collections.has,Option.isSome_none,Bool.false_eq_true,
      ite_false,CollectionKeys.put_miss h,Option.getD_none] at spec ⊢
    exact spec
  | some w =>
    simp only [Collections.getOrInsert,h,Collections.has,Option.isSome_some,ite_true,Option.getD_some] at spec ⊢
    exact spec

/-- Computed miss and subsequent write are separate point accesses. The
callback can replace the whole state between them, including inserting k. -/
theorem Agrees.computed {t : Index Value} {xs : MapData} (ok : t.Agrees xs)
    (k : Value) (miss : (t.access k).2 = none) :
    ∃ resume, getOrInsertComputed xs k true = .ok (.invoke (canon k) resume) ∧
      ∀ after (u : Index Value) (v : Value), u.Agrees after →
        (resume after v).1 = v ∧ (u.put k v).2.Agrees (resume after v).2 ∧
        (u.put k v).1 ≤ ceiling (size after) := by
  have no : lookup k xs = none := by rw [← ok.value,miss]; rfl
  refine ⟨fun after v => (v,Collections.put k v after),by simp [getOrInsertComputed,no],?_⟩
  exact fun _ _ v h => ⟨rfl,h.put k v,by rw [put_count]; exact h.bound k⟩

end Ecma262.CollectionCost.Index
