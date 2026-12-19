module

public import Ecma262.Runtime.CollectionAbruptBase

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CollectionAbrupt
open Collections CollectionKeys CollectionOrder

variable {δ : Dispatch} {p : EachContext α} {h m f : Heap} {e : Abrupt} {i j : Cursor}

private def eachBody (p : EachContext α) (i : Cursor) : Program (Cursor ⊕ Value) := do
  let (entry,j) := Collections.next (← p.entries p.obj) i
  let some (k,v) := entry | return .inr .undefined
  let _ ← call p.callback p.thisArg [p.project k v,k,.object p.obj]
  return .inl j

def Callback (p : EachContext α) (k : Value) (v : α) :=
  call p.callback p.thisArg [p.project k v,k,.object p.obj]

def EachMove (p : EachContext α) (h : Heap) (i : Cursor) (m : Heap) (j : Cursor) :=
  ∃ after xs k v reply,
    Runs p.δ h (p.entries p.obj) after (.ok xs) ∧ next xs i = (some (k,v),j) ∧
      Runs p.δ after (Callback p k v) m (.ok reply)

/-- The failing callback observes the next live entry in the heap left
by its predecessors. Its resulting heap and exception are returned as-is. -/
def EachHalt (p : EachContext α) (h : Heap) (i : Cursor) (f : Heap) (e : Abrupt) :=
  Runs p.δ h (p.entries p.obj) f (.error e) ∨
  ∃ after xs k v j,
    Runs p.δ h (p.entries p.obj) after (.ok xs) ∧ next xs i = (some (k,v),j) ∧
      Runs p.δ after (Callback p k v) f (.error e)

private theorem move_iff :
    Runs p.δ h (eachBody p i) m (.ok (.inl j)) ↔ EachMove p h i m j := by
  rw [eachBody]
  constructor
  · intro run
    obtain ⟨after,xs,read,tail⟩ := normal run
    rcases step : next xs i with ⟨_|⟨k,v⟩,cursor⟩ <;> rw [step] at tail
    · cases tail
    obtain ⟨_,reply,ask,stay⟩ := normal tail
    cases stay
    exact ⟨_,_,_,_,reply,read,step,ask⟩
  · rintro ⟨_,_,_,_,_,read,step,ask⟩
    apply Runs.bind_normal read
    rw [step]
    exact Runs.bind_normal ask .done

private theorem halt_iff :
    Runs p.δ h (eachBody p i) f (.error e) ↔ EachHalt p h i f e := by
  rw [eachBody]
  constructor
  · intro run
    rcases bind_error.mp run with fail|⟨after,xs,read,tail⟩
    · exact .inl fail
    rcases step : next xs i with ⟨_|⟨k,v⟩,cursor⟩ <;> rw [step] at tail
    · cases tail
    rcases bind_error.mp tail with fail|⟨_,_,_,bad⟩
    · exact .inr ⟨_,_,_,_,_,read,step,fail⟩
    cases bad
  · rintro (fail|⟨_,_,_,_,_,read,step,ask⟩)
    · exact Runs.bind_abrupt fail
    apply Runs.bind_normal read
    rw [step]
    exact Runs.bind_abrupt ask

theorem each_advance {n : Nat} (move : EachMove p h (.active n) m j) :
    ∃ pos, n ≤ pos ∧ j = .active (pos+1) ∧
      ∃ after xs k v reply, Runs p.δ h (p.entries p.obj) after (.ok xs) ∧
        xs[pos]? = some (some (k,v)) ∧ Runs p.δ after (Callback p k v) m (.ok reply) := by
  obtain ⟨_,_,_,_,_,read,step,ask⟩ := move
  obtain ⟨_,le,eq,slot,_⟩ := next_hit step
  exact ⟨_,le,eq,_,_,_,_,_,read,slot,ask⟩

theorem each_position {n : Nat} (history : Prefix (EachMove p) h (.active n) m j) :
    ∃ pos, n ≤ pos ∧ j = .active pos := by
  generalize eq : Cursor.active n = i at history
  induction history generalizing n with
  | nil => exact ⟨_,Nat.le_refl _,eq.symm⟩
  | more step _ ih =>
    subst_vars
    obtain ⟨pos,le,rfl,_⟩ := each_advance step
    obtain ⟨_,le',rfl⟩ := ih rfl
    exact ⟨_,Nat.le_trans (Nat.le_succ_of_le le) le',rfl⟩

private theorem check_error {fn : Value} (bad : Runs δ h (isCallable fn) f (.error e)) : False := by
  cases fn <;> rw [isCallable] at bad <;> try solve | cases bad
  rcases bind_error.mp bad with read|⟨_,_,_,stop⟩
  · obtain ⟨_,_,_,eq⟩ := EnvironmentRecords.issued read
    contradiction
  cases stop

def EachFailure (p : EachContext α) (h f : Heap) (e : Abrupt) :=
  (Runs p.δ h (isCallable p.callback) f (.ok false) ∧ e = .fault .typeError) ∨
  ∃ start m pos, Runs p.δ h (isCallable p.callback) start (.ok true) ∧
    Prefix (EachMove p) start (.active 0) m (.active pos) ∧ EachHalt p m (.active pos) f e

theorem each_iff :
    Runs p.δ h (forEachEntry p.entries p.project p.obj p.callback p.thisArg) f (.error e) ↔
      EachFailure p h f e := by
  have looping {start : Heap} :
      Runs p.δ start (Program.repeatFrom (.active 0) (eachBody p)) f (.error e) ↔
        ∃ m t, Prefix (EachMove p) start (.active 0) m t ∧ EachHalt p m t f e :=
    repeat_error move_iff halt_iff
  unfold forEachEntry
  constructor
  · intro run
    rcases bind_error.mp run with bad|⟨_,enabled,check,tail⟩
    · exact False.elim (check_error bad)
    cases enabled with
    | false => cases tail; exact .inl ⟨check,rfl⟩
    | true =>
      obtain ⟨_,_,hist,stop⟩ := looping.mp tail
      obtain ⟨_,_,rfl⟩ := each_position hist
      exact .inr ⟨_,_,_,check,hist,stop⟩
  · rintro (⟨check,rfl⟩|⟨_,_,_,check,hist,stop⟩)
    · exact Runs.bind_normal check .done
    · exact Runs.bind_normal check (looping.mpr ⟨_,_,hist,stop⟩)

end Ecma262.Runtime.CollectionAbrupt
