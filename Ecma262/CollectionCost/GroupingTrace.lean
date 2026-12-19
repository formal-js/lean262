module

public import Ecma262.CollectionCost.Grouping
public import Ecma262.CollectionKeys.Grouping
public import Ecma262.CollectionOrder.Keys
public import Ecma262.Runtime.IteratorAbrupt

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Collections Ecma262.Runtime
open CollectionKeys (normal keys Valid)
open CollectionKeys.Grouping (asEntries)

abbrev Rows := List (Value × Value)

def batch (s : Buckets) (rows : Rows) : Output :=
  finish (rows.foldl (fun b x => accept b x.1 x.2) s)

def select (q : Value) (rows : Rows) : List Value :=
  rows.filterMap fun row => if row.1.sameValueZero q then some row.2 else none

def order (rows : Rows) := (rows.map (fun row => canon row.1)).eraseDups

theorem batch_cons (s : Buckets) (k v : Value) (rows : Rows) :
    batch s ((k,v)::rows) = batch (accept s k v) rows := rfl

theorem ordered_keys (s : Buckets) (rows : Rows) :
    keys (asEntries (batch s rows)) =
      CollectionOrder.extend (keys (asEntries (finish s))) (rows.map (fun row => canon row.1)) := by
  induction rows generalizing s with
  | nil => simp [batch]
  | cons row rest ih =>
    obtain ⟨k,v⟩ := row
    rw [batch_cons,ih,finish_accept,CollectionKeys.Grouping.group_update,
      CollectionKeys.keys_put,List.map_cons,CollectionOrder.extend_cons]
    simp only [CollectionKeys.has_iff]

theorem stable (s : Buckets) (rows : Rows) (q : Value) :
    (lookup q (asEntries (batch s rows))).getD [] =
      (lookup q (asEntries (finish s))).getD [] ++ select q rows := by
  induction rows generalizing s with
  | nil => simp [batch,select]
  | cons row rest ih =>
    obtain ⟨k,v⟩ := row
    rw [batch_cons,ih,finish_accept,CollectionKeys.Grouping.payload]
    by_cases same : k.sameValueZero q = true
    · simp [select,same,CollectionKeys.lookup_congr _ same]
    · simp [select,same]

/-- The output of each successful callback is recorded before key
canonicalization. No restriction is placed on intervening heap changes. -/
inductive Trace (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value) :
    Heap → Nat → Heap → Rows → Prop where
  | done {i : Nat} (room : i < 2^53-1) (last : Runs δ h (it.takeValue r) f (.ok none)) :
      Trace δ r it cb h i f []
  | next {i : Nat} (room : i < 2^53-1)
      (take : Runs δ h (it.takeValue r) m (.ok (some v)))
      (key : Runs δ m (call cb .undefined [v,.number (.ofInt i)]) z (.ok k))
      (tail : Trace δ r it cb z (i+1) f rows) : Trace δ r it cb h i f ((k,v)::rows)

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {cb items : Value}
  {h f : Heap} {rows : Rows} {i : Nat} {gs : Output}

theorem Trace.limit (t : Trace δ r it cb h i f rows) : i + rows.length < 2^53-1 := by
  induction t <;> simp only [List.length_nil,List.length_cons] <;> omega

private theorem guarded {work : Program Value} {k : Value}
    (run : Runs δ h (it.onAbrupt r work) f (.ok k)) : Runs δ h work f (.ok k) := by
  obtain ⟨m,ans,called,rest⟩ := IteratorAbrupt.on_abrupt.mp run
  cases ans with
  | ok v =>
    obtain ⟨rfl,eq⟩ := rest
    cases eq
    exact called
  | error err =>
    cases err with
    | thrown => cases rest.1
    | returned => exact False.elim (CollectionKeys.Grouping.no_return rest)
    | fault => obtain ⟨_,_,eq,_⟩ := rest; contradiction

theorem completed {s : State}
    (run : Runs δ h (Program.repeatFrom s (step r it cb)) f (.ok gs)) :
    ∃ rows, Trace δ r it cb h s.1 f rows ∧ gs = batch s.2 rows := by
  let P := fun (x : Heap) (st : State) (y : Heap) (out : Outcome Output) =>
    out = .ok gs → ∃ rows, Trace δ r it cb x st.1 y rows ∧ gs = batch st.2 rows
  suffices P h s f (.ok gs) from this rfl
  refine EnvironmentRecords.iterate P ?_ ?_ ?_ (Conventions.repeat_iff.mp run)
  · rintro x y ⟨i,t⟩ result one eq
    cases eq
    rw [step] at one
    by_cases high : i ≥ (2^53-1 : Nat)
    · rw [ite_eq_left high] at one
      exact False.elim (CollectionKeys.Grouping.close_failure one)
    rw [ite_eq_right high] at one
    obtain ⟨m,item,take,done⟩ := normal one
    cases item with
    | none => cases done; exact ⟨[],.done (by omega) take,rfl⟩
    | some =>
      obtain ⟨_,_,_,impossible⟩ := normal done
      cases impossible
  · intro _ _ _ _ _ eq; contradiction
  · rintro x y z ⟨i,t⟩ next out one later eq
    rw [step] at one
    by_cases high : i ≥ (2^53-1 : Nat)
    · rw [ite_eq_left high] at one
      exact False.elim (CollectionKeys.Grouping.close_failure one)
    rw [ite_eq_right high] at one
    obtain ⟨m,item,take,done⟩ := normal one
    cases item with
    | none => cases done
    | some v =>
      obtain ⟨_,k,observed,success⟩ := normal done
      cases success
      obtain ⟨rows,trace,values⟩ := later eq
      exact ⟨(k,v)::rows,.next (by omega) take (guarded observed) trace,values⟩

def acquire (r : Realm) (items cb : Value) : Program IteratorRecord := do
  Program.fromResult items.requireObjectCoercible
  unless ← isCallable cb do return ← .raise .typeError
  getSyncIterator r items

theorem grouped (run : Runs δ h (collect r items cb) f (.ok gs)) :
    ∃ start it rows, Runs δ h (acquire r items cb) start (.ok it) ∧
      Trace δ r it cb start 0 f rows ∧ rows.length < 2^53-1 ∧
      Valid (asEntries gs) ∧ gs.map Prod.fst = order rows ∧
      ∀ q, (lookup q (asEntries gs)).getD [] = select q rows := by
  have valid := CollectionKeys.Grouping.canonical_groups ((collect_iff r items cb).mp run)
  unfold collect at run
  obtain ⟨_,_,check,rest⟩ := normal run
  obtain ⟨_,allowed,callable,tail⟩ := normal rest
  cases allowed with
  | false => cases tail
  | true =>
    obtain ⟨start,it,acquired,loop⟩ := normal tail
    obtain ⟨rows,trace,rfl⟩ := completed loop
    refine ⟨start,it,rows,?_,trace,by simpa using trace.limit,valid,?_,?_⟩
    · exact check.bind_normal (callable.bind_normal acquired)
    · have eq := ordered_keys empty rows
      rw [finish_empty,show keys (asEntries []) = [] from rfl,CollectionOrder.extend_empty] at eq
      unfold keys asEntries at eq
      rw [List.filterMap_map] at eq
      change List.filterMap (some ∘ Prod.fst) (batch empty rows) = _ at eq
      rw [List.filterMap_eq_map] at eq
      exact eq
    · exact fun q => by simpa only [finish_empty,show asEntries [] = [] from rfl,lookup,
        Option.getD_none,List.nil_append] using stable empty rows q

end Ecma262.CollectionCost.Grouping
