module

public import Ecma262.CollectionOrder.Cursor
public import Ecma262.CollectionOrder.Loop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionOrder
open Collections CollectionKeys Ecma262.Runtime

structure Entry (α : Type) where
  data : Entries α
  pos : Nat
  key : Value
  value : α

structure EachContext (α : Type) where
  δ : Dispatch
  entries : ObjectId → Program (Entries α)
  project : Value → α → Value
  obj : ObjectId
  callback : Value
  thisArg : Value

/-- Complete successful callback trace of Map.prototype.forEach or
Set.prototype.forEach. The cursor advances by physical list index, not
by key or by count of callback invocations. -/
inductive Each (p : EachContext α) : Heap → Nat → List (Entry α) → Heap → Entries α → Prop
  | done (read : Runs p.δ h (p.entries p.obj) last (.ok xs))
      (stop : next xs (.active i) = (none,j)) : Each p h i [] last xs
  | more (read : Runs p.δ h (p.entries p.obj) m (.ok xs))
      (hit : next xs (.active i) = (some (k,v),.active (n+1)))
      (callback : Runs p.δ m
        (call p.callback p.thisArg [p.project k v,k,.object p.obj]) after (.ok reply))
      (later : Each p after (n+1) rest last final) :
      Each p h i (⟨xs,n,k,v⟩::rest) last final

variable {p : EachContext α} {h f : Heap} {i n : Nat} {trace : List (Entry α)}
    {final : Entries α} {v : Value}

theorem Each.ordered (walk : Each p h i trace f final) :
    (∀ e ∈ trace, i ≤ e.pos ∧ e.data[e.pos]? = some (some (e.key,e.value))) ∧
      trace.Pairwise (fun e e' => e.pos < e'.pos) := by
  induction walk with
  | done => simp
  | more _ hit _ _ ih =>
    obtain ⟨_,le,eq,slot,_⟩ := next_hit hit
    cases eq
    rw [List.forall_mem_cons,List.pairwise_cons]
    exact ⟨⟨⟨le,slot⟩,fun e mem => ⟨Nat.le_trans (Nat.le_succ_of_le le) (ih.1 e mem).1,
      (ih.1 e mem).2⟩⟩,fun e mem => (ih.1 e mem).1,ih.2⟩

theorem Each.stable (walk : Each p h i trace f final)
    (same : ∀ e ∈ trace, e.data = final) : trace.map Entry.key = keys (final.drop i) := by
  induction walk with
  | done _ stop => exact (next_end stop).symm
  | more _ hit _ _ ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp same
    obtain ⟨_,_,eq,_,tail⟩ := next_hit hit
    cases eq
    rw [List.map_cons,ih rest]
    simp only at here
    subst_vars
    exact tail.symm

private theorem scan_bound {xs : Entries α} {k u : Value} {a b : α} {d : Nat}
    (hit : scan i xs = (some (k,a),.active (n+1)))
    (live : xs[d]? = some (some (u,b))) : n ≤ i+d := by
  induction xs generalizing i d with
  | nil => cases hit
  | cons x xs ih =>
    rcases x with _|pair
    · cases d with
      | zero => cases live
      | succ d =>
        have := ih (i := i+1) (d := d) hit live
        omega
    · cases hit
      omega

/-- If a slot stays populated on every remaining observation it cannot
be skipped. Apply this also to the remaining trace just after an insertion.
The key need not be novel and the rest of the collection may change. -/
theorem Each.persistent (walk : Each p h i trace f final) (future : i ≤ n)
    {k : Value} {a : α} (live : ∀ e ∈ trace, e.data[n]? = some (some (k,a)))
    (atEnd : final[n]? = some (some (k,a))) :
    ∃ e ∈ trace, e.pos = n ∧ e.key = k ∧ e.value = a := by
  induction walk with
  | @done h last xs i j read stop =>
    have slot : (xs.drop i)[n-i]? = some (some (k,a)) := by
      rw [List.getElem?_drop,Nat.add_sub_of_le future,atEnd]
    have here := mem_of_slot slot
    rw [next_end stop] at here
    contradiction
  | @more h m xs i key value pos after reply rest last data read hit ask later ih =>
    obtain ⟨here,more⟩ := List.forall_mem_cons.mp live
    have slot : (xs.drop i)[n-i]? = some (some (k,a)) := by
      rw [List.getElem?_drop,Nat.add_sub_of_le future]
      exact here
    have bound := scan_bound (i := i) hit slot
    by_cases eq : pos = n
    · subst pos
      obtain ⟨_,_,eq,found,_⟩ := next_hit hit
      cases eq
      simp only at here
      rw [here] at found
      cases found
      exact ⟨_,List.mem_cons_self ..,rfl,rfl,rfl⟩
    obtain ⟨e,mem,test⟩ := ih (by omega) more atEnd
    exact ⟨e,List.mem_cons_of_mem _ mem,test⟩

private def eachBody (p : EachContext α) (i : Cursor) : Program (Cursor ⊕ Value) := do
  let (entry,j) := Collections.next (← p.entries p.obj) i
  let some (k,v) := entry | return .inr .undefined
  let _ ← call p.callback p.thisArg [p.project k v,k,.object p.obj]
  return .inl j

private theorem eachLoop
    (run : Runs p.δ h (Program.repeatFrom (.active i) (eachBody p)) f (.ok v)) :
    v = .undefined ∧ ∃ tests final, Each p h i tests f final := by
  let motive := fun (x : Heap) (state : Cursor) (y : Heap) (out : Outcome Value) =>
    ∀ i, state = .active i → ∀ w, out = .ok w →
      w = .undefined ∧ ∃ tests final, Each p x i tests y final
  have proof : motive h (.active i) f (.ok v) := by
    refine EnvironmentRecords.iterate motive ?_ ?_ ?_ (Conventions.repeat_iff.mp run)
    · intro x y state value step pos eq w ok
      cases eq
      cases ok
      unfold eachBody at step
      obtain ⟨m,xs,read,rest⟩ := normal step
      rcases seen : next xs (.active pos) with ⟨_|⟨k,a⟩,j⟩ <;> rw [seen] at rest
      · cases rest
        exact ⟨rfl,[],xs,.done read seen⟩
      · obtain ⟨_,_,_,bad⟩ := normal rest
        cases bad
    · intro _ _ _ _ _ _ _ _ eq; contradiction
    · intro x y z state cursor value step ih pos eq w ok
      cases eq
      unfold eachBody at step
      obtain ⟨m,xs,read,rest⟩ := normal step
      rcases seen : next xs (.active pos) with ⟨_|⟨k,a⟩,j⟩ <;> rw [seen] at rest
      · cases rest
      · obtain ⟨_,_,callback,stay⟩ := normal rest
        cases stay
        obtain ⟨n,_,rfl,_⟩ := next_hit seen
        obtain ⟨done,tests,final,tail⟩ := ih _ rfl w ok
        exact ⟨done,_,final,.more read seen callback tail⟩
  exact proof i rfl v rfl

theorem forEach
    (run : Runs p.δ h (forEachEntry p.entries p.project p.obj p.callback p.thisArg) f (.ok v)) :
    v = .undefined ∧ ∃ m tests final, Runs p.δ h (isCallable p.callback) m (.ok true) ∧
      Each p m 0 tests f final := by
  unfold forEachEntry at run
  obtain ⟨m,enabled,checked,rest⟩ := normal run
  cases enabled with
  | false => cases rest
  | true =>
    obtain ⟨done,tests,xs,walk⟩ := eachLoop (p := p) (i := 0) rest
    exact ⟨done,_,tests,xs,checked,walk⟩

variable {δ : Dispatch} {obj : ObjectId} {r : Realm} {args : List Value}

private theorem checked {fn : Value} (run : Runs δ h (isCallable fn) f (.ok true)) :
    f = h := by
  cases fn <;> rw [isCallable] at run <;> try solve | cases run
  obtain ⟨m,c,read,rest⟩ := normal run
  obtain ⟨_,_,rfl,_⟩ := EnvironmentRecords.issued read
  exact (EnvironmentRecords.finish_iff.mp rest).1

private theorem map_read {xs : MapData} (read : Runs δ h (mapEntries obj) f (.ok xs)) :
    f = h := by
  unfold mapEntries at read
  obtain ⟨_,c,got,rest⟩ := normal read
  obtain ⟨_,_,rfl,_⟩ := EnvironmentRecords.issued got
  cases eq : c.mapData <;> rw [eq] at rest <;> cases rest
  rfl

theorem setForEach {iter : Realm → ObjectId → Bool → Program Value}
    (run : Runs δ h (setMethodWith iter r .forEach (.object obj) args) f (.ok v)) :
    v = .undefined ∧ ∃ tests data,
      Each ⟨δ,setEntries,fun k _ => k,obj,argument args 0,argument args 1⟩ h 0 tests f data := by
  unfold setMethodWith at run
  obtain ⟨_,_,req,rest⟩ := normal run
  rw [requireObject] at req
  cases req
  obtain ⟨_,_,read,go⟩ := normal rest
  obtain rfl := (read_entries read).1
  obtain ⟨done,_,tests,data,ok,walk⟩ := forEach
    (p := ⟨δ,setEntries,fun k _ => k,obj,argument args 0,argument args 1⟩) go
  obtain rfl := checked ok
  exact ⟨done,tests,data,walk⟩

theorem mapForEach {iter : Realm → ObjectId → IterKind → Program Value}
    (run : Runs δ h (mapMethodWith iter r .forEach (.object obj) args) f (.ok v)) :
    v = .undefined ∧ ∃ tests data,
      Each ⟨δ,mapEntries,fun _ a => a,obj,argument args 0,argument args 1⟩ h 0 tests f data := by
  unfold mapMethodWith at run
  obtain ⟨_,_,req,rest⟩ := normal run
  rw [requireObject] at req
  cases req
  obtain ⟨_,_,read,go⟩ := normal rest
  obtain rfl := map_read read
  obtain ⟨done,_,tests,data,ok,walk⟩ := forEach
    (p := ⟨δ,mapEntries,fun _ a => a,obj,argument args 0,argument args 1⟩) go
  obtain rfl := checked ok
  exact ⟨done,tests,data,walk⟩

end Ecma262.CollectionOrder
