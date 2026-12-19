module

public import Ecma262.Collections

@[expose] public section

namespace Ecma262.CollectionKeys
open Collections

/-- Key order visible to iterators in a fixed state. Deleted entries
and the old slots of a cleared collection have no key. -/
def keys (xs : Entries α) := xs.filterMap (fun x => x.map Prod.fst)

/-- Every stored key is canonical. No canonical key occurs twice. -/
structure Valid (xs : Entries α) : Prop where
  unique : (keys xs).Nodup
  canonical : ∀ k ∈ keys xs, canon k = k

variable {α : Type} {xs ys : Entries α} {k l u : Value} {v w : α} {i j : Nat}

@[simp] theorem keys_nil : keys ([] : Entries α) = [] := rfl
@[simp] theorem keys_hole : keys (none :: xs) = keys xs := rfl
@[simp] theorem keys_cons : keys (some (k,v) :: xs) = k :: keys xs := rfl
@[simp] theorem keys_append : keys (xs ++ ys) = keys xs ++ keys ys :=
  List.filterMap_append

theorem mem_keys : k ∈ keys xs ↔ ∃ v, some (k,v) ∈ xs := by
  simp [keys,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,mem,x,rfl⟩; exact ⟨x,mem⟩
  · rintro ⟨x,mem⟩; exact ⟨_,mem,x,rfl⟩

theorem mem_of_slot (slot : xs[i]? = some (some (k,v))) : k ∈ keys xs :=
  mem_keys.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨_,slot⟩⟩

theorem size_keys (xs : Entries α) : size xs = (keys xs).length := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with _|⟨k,v⟩ <;> simp [size] at ih ⊢ <;> omega

theorem has_iff : has xs k = true ↔ canon k ∈ keys xs := by
  induction xs with
  | nil => simp [has,lookup]
  | cons entry xs ih =>
    rcases entry with _|⟨l,v⟩
    · exact ih
    by_cases same : l = canon k
    · simp [has,lookup,same]
    · simp [has,lookup,same,Ne.symm same] at ih ⊢; exact ih

theorem absent_iff : lookup k xs = none ↔ canon k ∉ keys xs := by
  rw [←has_iff,has]
  simp

theorem lookup_congr (xs : Entries α) (same : k.sameValueZero l = true) :
    lookup k xs = lookup l xs := by
  have eq : canon k = canon l := (Value.key_equivalence k l).mp same
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with _|⟨u,v⟩
    · exact ih
    simp only [lookup,eq,ih]

theorem Valid.nil : Valid ([] : Entries α) := ⟨by simp,by simp⟩

theorem Valid.tail {x : Option (Value × α)} (ok : Valid (x :: xs)) : Valid xs := by
  rcases x with _|⟨k,v⟩
  · exact ⟨ok.unique,ok.canonical⟩
  exact ⟨(List.nodup_cons.mp ok.unique).2,fun l mem => ok.canonical l (.tail _ mem)⟩

theorem Valid.same (ok : Valid xs) (stored : l ∈ keys xs) :
    l.sameValueZero k = true ↔ l = canon k := by
  rw [Value.key_equivalence]
  change canon l = _ ↔ _
  rw [ok.canonical l stored]
  rfl

/-- A successful lookup is exactly a record with the queried
SameValueZero class and the observed payload. -/
theorem Valid.lookup_iff (ok : Valid xs) :
    lookup k xs = some v ↔ some (canon k,v) ∈ xs := by
  induction xs with
  | nil => simp [lookup]
  | cons entry xs ih =>
    rcases entry with _|⟨l,w⟩
    · simpa [lookup] using ih ok.tail
    by_cases eq : l = canon k
    · subst l
      have absent : some (canon k,v) ∉ xs :=
        fun mem => (List.nodup_cons.mp ok.unique).1 (mem_keys.mpr ⟨_,mem⟩)
      simp [lookup,absent,eq_comm]
    · simp [lookup,eq,Ne.symm eq,ih ok.tail]

theorem Valid.observed (ok : Valid xs) :
    lookup k xs = some v ↔
      ∃ (i : Nat) (l : Value), xs[i]? = some (some (l,v)) ∧ l.sameValueZero k = true := by
  rw [ok.lookup_iff,List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,slot⟩
    exact ⟨i,_,slot,(ok.same (mem_of_slot slot)).mpr rfl⟩
  · rintro ⟨i,l,slot,same⟩
    obtain rfl := (ok.same (mem_of_slot slot)).mp same
    exact ⟨i,slot⟩

theorem Valid.position (ok : Valid xs) (first : xs[i]? = some (some (k,v)))
    (second : xs[j]? = some (some (k,w))) : i = j := by
  induction xs generalizing i j with
  | nil => simp at first
  | cons entry xs ih =>
    cases i <;> cases j
    · rfl
    · cases first
      exact False.elim ((List.nodup_cons.mp ok.unique).1 (mem_of_slot second))
    · cases second
      exact False.elim ((List.nodup_cons.mp ok.unique).1 (mem_of_slot first))
    · exact congrArg Nat.succ (ih ok.tail first second)

theorem Valid.same_slot (ok : Valid xs) (first : xs[i]? = some (some (k,v)))
    (second : xs[j]? = some (some (l,w))) (same : k.sameValueZero l = true) :
    i = j ∧ k = l ∧ v = w := by
  have eq := ((ok.same (mem_of_slot first)).mp same).trans (ok.canonical _ (mem_of_slot second))
  subst l
  obtain rfl := ok.position first second
  cases first.symm.trans second
  exact ⟨rfl,rfl,rfl⟩

theorem put_miss (miss : lookup k xs = none) :
    put k v xs = xs ++ [some (canon k,v)] := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with _|⟨l,w⟩
    · exact congrArg (none :: ·) (ih miss)
    simp only [lookup] at miss
    by_cases eq : l = canon k
    · simp [eq] at miss
    simp only [ite_eq_right eq] at miss
    simp [put,eq,ih miss]

theorem keys_hit (hit : lookup k xs = some w) (v : α) :
    keys (put k v xs) = keys xs := by
  induction xs with
  | nil => contradiction
  | cons entry xs ih =>
    rcases entry with _|⟨l,u⟩
    · exact ih hit
    by_cases eq : l = canon k
    · simp [put,eq]
    simp only [lookup,ite_eq_right eq] at hit
    simp [put,eq,ih hit]

theorem keys_put (xs : Entries α) (k : Value) (v : α) :
    keys (put k v xs) = if has xs k then keys xs else keys xs ++ [canon k] := by
  cases entry : lookup k xs with
  | none => simp [has,entry,put_miss entry]
  | some w => simp [has,entry,keys_hit entry]

theorem Valid.put_key (ok : Valid xs) (k : Value) (v : α) : Valid (put k v xs) := by
  constructor
  · rw [keys_put]
    split
    · exact ok.unique
    · rename_i absent
      have fresh := mt has_iff.mpr absent
      exact List.nodup_append.mpr ⟨ok.unique,by simp,
        by rintro z mem u hu; obtain rfl := List.mem_singleton.mp hu
           exact fun e => fresh (e ▸ mem)⟩
  · intro u mem
    rw [keys_put] at mem
    split at mem
    · exact ok.canonical u mem
    rcases List.mem_append.mp mem with existsKey|new
    · exact ok.canonical u existsKey
    obtain rfl := List.mem_singleton.mp new
    exact Value.canonical_idempotent _

theorem lookup_updated (xs : Entries α) (k l : Value) (v : α) :
    lookup l (put k v xs) =
      if k.sameValueZero l then some v else lookup l xs := by
  split
  · rename_i same
    rw [←lookup_congr _ same,lookup_put]
  · rename_i other
    exact lookup_other _ _ _ _ (mt (Value.key_equivalence k l).mpr other)

theorem delete_result (xs : Entries α) (k : Value) :
    (delete k xs).1 = has xs k ∧ (keys (delete k xs).2) = (keys xs).erase (canon k) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons entry xs ih =>
    rcases entry with _|⟨l,w⟩
    · simpa [has,lookup,delete] using ih
    by_cases eq : l = canon k <;>
      simp [has,lookup,delete,eq] at ih ⊢
    exact ih

theorem Valid.delete_key (ok : Valid xs) (k : Value) : Valid (delete k xs).2 := by
  constructor
  · rw [(delete_result _ _).2]
    exact ok.unique.erase _
  · intro u mem
    rw [(delete_result _ _).2] at mem
    exact ok.canonical _ (List.erase_sublist.subset mem)

theorem lookup_deleted_other (xs : Entries α) (diff : canon k ≠ canon l) :
    lookup l (delete k xs).2 = lookup l xs := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with _|⟨u,w⟩
    · exact ih
    by_cases eq : u = canon k <;> simp [delete,lookup,eq,diff,ih]

theorem Valid.lookup_deleted (ok : Valid xs) (k l : Value) :
    lookup l (delete k xs).2 = if k.sameValueZero l then none else lookup l xs := by
  split
  · rename_i same
    rw [←lookup_congr _ same,absent_iff,(delete_result _ _).2]
    exact ok.unique.not_mem_erase
  · rename_i other
    exact lookup_deleted_other _ (mt (Value.key_equivalence k l).mpr other)

theorem keys_clear (xs : Entries α) : keys (clear xs) = [] := by
  induction xs <;> simp_all [clear]

theorem valid_clear (xs : Entries α) : Valid (clear xs) :=
  ⟨by simp [keys_clear],by simp [keys_clear]⟩

theorem Valid.reinsert (ok : Valid xs) (k : Value) (v : α) :
    put k v (delete k xs).2 = (delete k xs).2 ++ [some (canon k,v)] := by
  apply put_miss
  rw [ok.lookup_deleted,ite_eq_left ((Value.key_equivalence k k).mpr rfl)]

theorem set_has (xs : SetData) (k : Value) : setHas xs k = has xs k := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with _|⟨l,w⟩
    · simpa [setHas,setIndex,has,lookup] using ih
    by_cases same : l = canon k
    · simp [setHas,setIndex,has,lookup,same]
    simpa [setHas,setIndex,has,lookup,same] using ih

theorem set_add (xs : SetData) (k : Value) : setAdd xs k = put k () xs := by
  rw [setAdd,set_has]
  split
  · rename_i seen
    have mem := has_iff.mp seen
    clear seen
    induction xs with
    | nil => contradiction
    | cons entry xs ih =>
      rcases entry with _|⟨l,u⟩
      · exact congrArg (none :: ·) (ih mem)
      by_cases same : l = canon k
      · simp [put,same]
      · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
        simp [put,same,←ih tail]
  · rename_i miss
    exact (put_miss (absent_iff.mpr (mt has_iff.mpr miss))).symm

theorem Valid.add {xs : SetData} (ok : Valid xs) (k : Value) : Valid (setAdd xs k) := by
  rw [set_add]
  exact ok.put_key k ()

theorem index_entry {xs : SetData} (hit : setIndex xs k = some i) :
    xs[i]? = some (some (canon k,())) := by
  induction xs generalizing i with
  | nil => simp [setIndex] at hit
  | cons entry xs ih =>
    rw [setIndex,List.findIdx?_cons] at hit
    split at hit
    · rename_i matched
      cases hit
      rcases entry with _|⟨l,w⟩
      · contradiction
      simp at matched
      simp [matched]
    · obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih found

theorem Valid.index_iff {xs : SetData} (ok : Valid xs) :
    setIndex xs k = some i ↔
      ∃ l : Value, xs[i]? = some (some (l,())) ∧ l.sameValueZero k = true := by
  constructor
  · intro hit
    exact ⟨_,index_entry hit,(ok.same (mem_of_slot (index_entry hit))).mpr rfl⟩
  · rintro ⟨l,slot,same⟩
    obtain rfl := (ok.same (mem_of_slot slot)).mp same
    have seen : (setIndex xs k).isSome := by
      change setHas xs k = true
      rw [set_has,has_iff]
      exact mem_of_slot slot
    obtain ⟨j,hit⟩ := Option.isSome_iff_exists.mp seen
    rw [hit,ok.position (index_entry hit) slot]

theorem Valid.getOrInsert {xs : MapData} (ok : Valid xs) (k v : Value) :
    let pair := Collections.getOrInsert xs k v
    Valid pair.2 ∧ lookup k pair.2 = some pair.1 ∧
    pair.1 = (lookup k xs).getD v ∧
    pair.2 = if has xs k then xs else put k v xs := by
  cases hit : lookup k xs with
  | none =>
    simp only [Collections.getOrInsert,hit,has,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
      ←put_miss hit]
    exact ⟨ok.put_key _ _,lookup_put _ _ _,rfl,trivial⟩
  | some w => simp [Collections.getOrInsert,hit,has,ok]

/-- A computed miss supplies the canonical key. Re-entry may alter
the collection before the callback returns. The updated keys and the
lookup equation refer to that new state. -/
theorem computed {xs : MapData} (miss : lookup k xs = none) :
    ∃ resume, getOrInsertComputed xs k true = .ok (.invoke (canon k) resume) ∧
      ∀ after v, Valid after →
        (resume after v).1 = v ∧ Valid (resume after v).2 ∧
        (∀ l, lookup l (resume after v).2 =
          if k.sameValueZero l then some v else lookup l after) ∧
        keys (resume after v).2 =
          if has after k then keys after else keys after ++ [canon k] := by
  refine ⟨fun after v => (v,put k v after),by simp [getOrInsertComputed,miss],?_⟩
  exact fun after v ok => ⟨rfl,ok.put_key _ _,fun l => lookup_updated _ _ _ _,keys_put _ _ _⟩

end Ecma262.CollectionKeys
