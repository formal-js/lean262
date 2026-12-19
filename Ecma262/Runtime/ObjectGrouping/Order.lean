module

public import Ecma262.Runtime.ObjectGrouping.Group

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open ArgumentAudit (stepValue)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1800000

abbrev Rows := List (Key × Value)

def bucket (key : Key) : Groups Key → List Value
  | [] => []
  | (k,vs)::rest => if key = k then vs else bucket key rest

def keys (gs : Groups Key) := gs.map Prod.fst

def includeKey (ks : List Key) (k : Key) := if k ∈ ks then ks else ks ++ [k]

/-- The sequence of definitions follows the order of first occurrence.
This is distinct from ordinary own-key enumeration for integer indices. -/
def order (rows : Rows) := rows.foldl (fun ks row => includeKey ks row.1) []

def select (k : Key) (rows : Rows) :=
  rows.filterMap fun row => if k = row.1 then some row.2 else none

def batch (gs : Groups Key) (rows : Rows) :=
  rows.foldl (fun groups row => addToGroup row.1 row.2 groups) gs

theorem bucket_add (q k : Key) (v : Value) (gs : Groups Key) :
    bucket q (addToGroup k v gs) = bucket q gs ++ (if q = k then [v] else []) := by
  induction gs with
  | nil => simp [bucket,addToGroup]
  | cons pair rest ih =>
    obtain ⟨a,vs⟩ := pair
    by_cases same : k = a
    · subst k; by_cases yes : q = a <;> simp [addToGroup,bucket,yes]
    · by_cases matchQ : q = a
      · subst q; simp [addToGroup,bucket,same,Ne.symm same]
      · simp [addToGroup,bucket,same,matchQ,ih]

theorem keys_add (k : Key) (v : Value) (gs : Groups Key) :
    keys (addToGroup k v gs) = includeKey (keys gs) k := by
  induction gs with
  | nil => simp [keys,includeKey,addToGroup]
  | cons pair rest ih =>
    obtain ⟨a,vs⟩ := pair
    by_cases same : k = a
    · subst k; simp [addToGroup,keys,includeKey]
    · simp only [addToGroup,ite_eq_right same]
      change a :: keys (addToGroup k v rest) = includeKey (a :: keys rest) k
      rw [ih]
      by_cases occurs : k ∈ keys rest <;> simp [includeKey,occurs,same]

theorem keys_batch (gs : Groups Key) (rows : Rows) :
    keys (batch gs rows) = rows.foldl (fun ks row => includeKey ks row.1) (keys gs) := by
  induction rows generalizing gs with
  | nil => rfl
  | cons row rest ih =>
    simp only [batch,List.foldl_cons]
    rw [← keys_add]
    exact ih _

theorem distinct (rows : Rows) : (keys (batch [] rows)).Nodup := by
  rw [keys_batch]
  suffices aux : ∀ ks : List Key, ks.Nodup →
      (rows.foldl (fun ks row => includeKey ks row.1) ks).Nodup from aux [] (by simp)
  induction rows with
  | nil => exact fun _ h => h
  | cons row rest ih =>
    intro ks good
    apply ih
    simp only [includeKey]
    split
    · exact good
    · rename_i absent
      simp [List.nodup_append,good]; exact fun _ mem eq => absent (eq ▸ mem)

theorem stable (q : Key) (gs : Groups Key) (rows : Rows) :
    bucket q (batch gs rows) = bucket q gs ++ select q rows := by
  induction rows generalizing gs with
  | nil => simp [select,batch]
  | cons row rest ih =>
    change bucket q (batch (addToGroup row.1 row.2 gs) rest) = _
    rw [ih,bucket_add]
    by_cases same : q = row.1 <;> simp [select,same]

/-- A witness of exactly which key was produced for each yielded item.
Each subsequent next runs in the heap left by ToPropertyKey. The final
index check also applies to the step that observes exhaustion. -/
inductive Classified (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value) :
    Heap → Nat → Heap → Rows → Prop where
  | stop (room : i < 2^53-1) (exhaust : stepValue δ r it h f (.ok none)) :
      Classified δ r it cb h i f []
  | more {i : Nat} (room : i < 2^53-1)
      (take : stepValue δ r it h m (.ok (some v)))
      (answer : dispatchCall δ cb .undefined [v,.number (.ofInt i)] m z (.ok raw))
      (name : convert δ r raw z a (.ok k))
      (rest : Classified δ r it cb a (i+1) f rows) :
      Classified δ r it cb h i f ((k,v)::rows)

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {cb : Value} {h final : Heap}
    {i : Nat} {gs result : Groups Key} {rows : Rows}

theorem Classified.limit (t : Classified δ r it cb h i final rows) :
    i + rows.length < 2^53-1 := by
  induction t <;> simp only [List.length_nil,List.length_cons] <;> omega

private theorem complete {s : State} {out : Outcome (Groups Key)}
    (act : Drain (turn δ r it cb) h s final out) (eq : out = .ok result) :
    ∃ rows, Classified δ r it cb h s.1 final rows ∧ result = batch s.2 rows := by
  induction act with
  | done stop =>
    cases eq
    obtain ⟨room,last,same⟩ := done_iff.mp stop
    exact ⟨[],.stop room last,same⟩
  | failed => contradiction
  | advance step _ ih =>
    obtain ⟨room,_,v,_,_,k,take,call,key,rfl⟩ := next_iff.mp step
    obtain ⟨rows,trace,same⟩ := ih eq
    exact ⟨(k,v)::rows,.more room take call key trace,same⟩

theorem normal : collect (turn δ r it cb) (i,gs) h final (.ok result) ↔
    ∃ rows, Classified δ r it cb h i final rows ∧ result = batch gs rows := by
  refine ⟨fun act => complete act rfl,?_⟩
  rintro ⟨rows,trace,rfl⟩
  induction trace generalizing gs with
  | stop room last => exact .done (done_iff.mpr ⟨room,last,rfl⟩)
  | more room take call key _ ih =>
    exact .advance (next_iff.mpr ⟨room,_,_,_,_,_,take,call,key,rfl⟩) ih

/-- No purity, consistency or determinism assumption on the callback,
iterator, or key conversions. -/
theorem grouped (act : groups δ r items cb h final (.ok result)) :
    ∃ it start rows, ArgumentAudit.sync δ r items h start (.ok it) ∧
      Classified δ r it cb start 0 final rows ∧ rows.length < 2^53-1 ∧
      keys result = order rows ∧ (keys result).Nodup ∧
      ∀ k, bucket k result = select k rows := by
  obtain ⟨m,_,check,rest⟩ := followed_ok.mp act
  have same : m = h := by
    cases items <;> first | exact check.1 | cases check.2
  subst m
  obtain ⟨a,yes,slotCheck,rest⟩ := followed_ok.mp rest
  have same : a = h := by
    cases cb <;> first | exact slotCheck.1 | skip
    obtain ⟨_,_,⟨_,_,rfl,_⟩,rfl,_⟩ := followed_ok.mp slotCheck
    rfl
  subst a
  split at rest
  · obtain ⟨_,_,get,loop⟩ := followed_ok.mp rest
    obtain ⟨rows,t,rfl⟩ := normal.mp loop
    exact ⟨_,_,rows,get,t,by simpa using t.limit,keys_batch [] rows,distinct rows,
      fun k => by simpa [bucket] using stable k [] rows⟩
  · cases rest.2

end Ecma262.Runtime.ObjectGrouping
