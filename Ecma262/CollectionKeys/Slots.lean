module

public import Ecma262.CollectionKeys.Sets

@[expose] public section

namespace Ecma262.CollectionKeys
open Collections

variable {α : Type} {xs : Entries α} {i j : Nat} {u k : Value} {v : α}

/-- The invariant is equivalent to canonical storage plus uniqueness
of the slot for each SameValueZero class, ignoring empty slots. -/
theorem valid_iff :
    Valid xs ↔
      (∀ (i : Nat) (u : Value) (v : α), xs[i]? = some (some (u,v)) → canon u = u) ∧
      ∀ (i j : Nat) (k u : Value) (v w : α), xs[i]? = some (some (k,v)) →
        xs[j]? = some (some (u,w)) → k.sameValueZero u = true → i = j := by
  constructor
  · intro ok
    exact ⟨fun _ _ _ hit => ok.canonical _ (mem_of_slot hit),
      fun _ _ _ _ _ _ first second same => (ok.same_slot first second same).1⟩
  rintro ⟨canonical,unique⟩
  constructor
  · clear canonical
    induction xs with
    | nil => simp
    | cons entry xs ih =>
      have tail := ih (fun i j k u v w x y same =>
        Nat.succ.inj (unique (i+1) (j+1) k u v w x y same))
      rcases entry with _|⟨k,v⟩
      · exact tail
      refine List.nodup_cons.mpr ⟨?_,tail⟩
      intro mem
      obtain ⟨w,seen⟩ := mem_keys.mp mem
      obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp seen
      have bad := unique 0 (j+1) k k v w rfl slot ((Value.key_equivalence k k).mpr rfl)
      contradiction
  · intro k mem
    obtain ⟨v,seen⟩ := mem_keys.mp mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp seen
    exact canonical _ _ _ slot

/-- Updates to an existing key affect exactly its slot. Deletion
leaves a hole at exactly the same index, even if the query was -0. -/
theorem Valid.update_slot (ok : Valid xs) (seen : xs[i]? = some (some (u,v)))
    (same : u.sameValueZero k = true) (w : α) :
    put k w xs = xs.set i (some (u,w)) ∧ delete k xs = (true,xs.set i none) := by
  obtain rfl := (ok.same (mem_of_slot seen)).mp same
  clear same
  induction xs generalizing i with
  | nil => cases seen
  | cons entry xs ih =>
    cases i with
    | zero => cases seen; simp [put,delete]
    | succ i =>
      have pair := ih ok.tail (i := i) seen
      rcases entry with _|⟨z,val⟩
      · simp [put,delete,pair.1,pair.2]
      have diff : z ≠ canon k := fun eq =>
        (List.nodup_cons.mp ok.unique).1 (eq.symm ▸ (mem_of_slot (xs := xs) (i := i) seen))
      simp [put,delete,diff,pair.1,pair.2]

theorem delete_miss (miss : lookup k xs = none) : delete k xs = (false,xs) := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with _|⟨l,w⟩
    · simp [delete,ih miss]
    by_cases eq : l = canon k
    · simp [lookup,eq] at miss
    · simp only [lookup,ite_eq_right eq] at miss
      simp [delete,eq,ih miss]

theorem size_put (xs : Entries α) (k : Value) (v : α) :
    size (put k v xs) = if has xs k then size xs else size xs + 1 := by
  rw [size_keys,keys_put,size_keys]
  split <;> simp

theorem size_delete (xs : Entries α) (k : Value) :
    size (delete k xs).2 = if has xs k then size xs - 1 else size xs := by
  split
  · rename_i hit
    rw [size_keys,(delete_result _ _).2,size_keys,List.length_erase_of_mem (has_iff.mp hit)]
  · rename_i miss
    rw [delete_miss (absent_iff.mpr (mt has_iff.mpr miss))]

theorem size_clear (xs : Entries α) : size (clear xs) = 0 := by
  rw [size_keys,keys_clear]; rfl

theorem put_hit {k : Value} (hit : lookup k xs = some v) : put k v xs = xs := by
  induction xs with
  | nil => cases hit
  | cons entry xs ih =>
    rcases entry with _|⟨u,w⟩
    · exact congrArg (none :: ·) (ih hit)
    by_cases eq : u = canon k
    · simp only [lookup,ite_eq_left eq] at hit
      cases hit; simp [put,eq]
    · simp only [lookup,ite_eq_right eq] at hit
      simp [put,eq,ih hit]

theorem getOrInsert_eq (xs : MapData) (key value : Value) :
    let result := Collections.getOrInsert xs key value
    result.2 = put key result.1 xs := by
  cases found : lookup key xs with
  | none => simp [Collections.getOrInsert,found,put_miss found]
  | some v => simp [Collections.getOrInsert,found,put_hit found]

/-- Per-key membership after any productive step of the Set keys
iterator. A yielded duplicate is tested against the *current* receiver,
which may have changed since an earlier yield of the same key. -/
def replaceMembership (op : Keys) (present prior : Bool) : Bool :=
  match op with
  | .union => true
  | .difference => false
  | .intersection => present || prior
  | .symmetricDifference => !present
  | .disjoint | .superset => prior

theorem update_membership (it : ι) (op : Keys) (current : SetData)
    {data result : SetData} (ok : Valid data)
    (step : afterKey it op data current (some k) = .iterate it op result)
    (query : Value) :
    setHas result query =
      if k.sameValueZero query then
        replaceMembership op (setHas current k) (setHas data query)
      else setHas data query := by
  cases op <;> cases hit : setHas current k <;>
    simp only [afterKey,hit,Bool.false_eq_true,↓reduceIte] at step <;>
    cases step <;> rw [replaceMembership] <;>
    cases same : k.sameValueZero query <;> simp [has_add,ok.has_delete,same]

/-- A finite sequence of actual StepIterator responses. Each records
the receiver data seen *after* that yield. -/
inductive Yields (it : ι) (op : Keys) :
    SetData → List (Value × SetData) → SetData → Prop where
  | nil : Yields it op data [] data
  | more (hit : afterKey it op data current (some value) = .iterate it op ys)
      (later : Yields it op ys trace zs) : Yields it op data ((value,current) :: trace) zs

def membership (op : Keys) (query : Value) (initial : Bool)
    (trace : List (Value × SetData)) : Bool :=
  trace.foldl (fun prior event =>
    if event.1.sameValueZero query then
      replaceMembership op (setHas event.2 event.1) prior
    else prior) initial

theorem Yields.result {it : ι} {op : Keys} {data result : SetData} {trace}
    (history : Yields it op data trace result) (ok : Valid data) :
    Valid result ∧ ∀ query, setHas result query =
      membership op query (setHas data query) trace := by
  induction history with
  | nil => exact ⟨ok,fun _ => rfl⟩
  | @more xs current k ys trace zs hit later ih =>
    have next := valid_key it op ok current (some k)
    rw [hit] at next
    obtain ⟨valid,eq⟩ := ih next
    exact ⟨valid,fun query => by rw [eq,update_membership it op current ok hit]; rfl⟩

end Ecma262.CollectionKeys
