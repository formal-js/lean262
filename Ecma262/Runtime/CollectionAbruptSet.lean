module

public import Ecma262.Runtime.CollectionAbruptClose
public import Ecma262.SumProof.Iterator

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CollectionAbrupt
open Collections CollectionKeys CollectionOrder CollectionKeys.Combine

/-- The source of a transition is always the current receiver list. The
original machine selects the correct snapshot and cursor for each method. -/
def requested (current : SetData) : State → Action IteratorRecord
  | .inl stage => advance current stage
  | .inr ready => ready

def RequestKeys (p : Context) := getIteratorFromMethod p.other p.record.keysMethod
def RequestHas (p : Context) (k : Value) := call (.object p.record.hasMethod) p.other [k]

/-- All and only requests which can continue with another loop iteration.
No output is recorded for terminal actions. -/
def Continue (p : Context) (h : Heap) (a : Action IteratorRecord) (m : Heap) (t : State) :=
  match a with
  | .getIterator k => ∃ it current, Get p h m it current ∧ t = Sum.inl (k it current)
  | .has key k => ∃ yes, Asked p h m key yes ∧ t = Sum.inl (k yes)
  | .stepIterator it k => ∃ value current,
      Runs p.δ h (SumProof.readNext p.r it) m (.ok value) ∧
      Seen p m current ∧ t = Sum.inl (k current value)
  | .closeIterator it stage => CloseOk p.δ p.r it h m ∧ t = Sum.inl stage
  | .createSet _ | .returnFlag _ => False

def Move (p : Context) (h : Heap) (s : State) (m : Heap) (t : State) :=
  ∃ current, Seen p h current ∧ Continue p h (requested current s) m t

def Lost (p : Context) (h f : Heap) (e : Abrupt) :=
  Runs p.δ h (setEntries p.obj) f (.error e)

/-- A failing IteratorStepValue is propagated directly. Only an explicit
close request can perform a return lookup. A successful user call followed
by an invalidated receiver slot is distinguished for arbitrary dispatches. -/
def Failed (p : Context) (h : Heap) (a : Action IteratorRecord) (f : Heap) (e : Abrupt) :=
  match a with
  | .getIterator _ => Runs p.δ h (RequestKeys p) f (.error e) ∨
      ∃ m it, Runs p.δ h (RequestKeys p) m (.ok it) ∧ Lost p m f e
  | .stepIterator it _ => Runs p.δ h (SumProof.readNext p.r it) f (.error e) ∨
      ∃ m step, Runs p.δ h (SumProof.readNext p.r it) m (.ok step) ∧ Lost p m f e
  | .has key _ => Runs p.δ h (RequestHas p key) f (.error e)
  | .closeIterator it _ => CloseError p.δ p.r it h f e
  | .createSet _ | .returnFlag _ => False

def Halt (p : Context) (h : Heap) (s : State) (f : Heap) (e : Abrupt) :=
  Lost p h f e ∨ ∃ current, Seen p h current ∧ Failed p h (requested current s) f e

variable {p : Context} {a : Action IteratorRecord} {h m f : Heap} {s t : State}
    {e : Abrupt} {δ : Dispatch} {r : Realm} {obj : ObjectId} {other : Value} {op : SetOp}

theorem lost_iff : Lost p h f e ↔
    f = h ∧ e = .fault .typeError ∧ ∃ cell, h.objects p.obj = some cell ∧ cell.setData = none := by
  unfold Lost setEntries
  constructor
  · intro run
    rcases bind_error.mp run with bad|⟨_,cell,read,more⟩
    · obtain ⟨_,_,_,eq⟩ := EnvironmentRecords.issued bad
      contradiction
    obtain ⟨_,live,rfl,eq⟩ := EnvironmentRecords.issued read
    cases eq
    cases slot : cell.setData <;> rw [slot] at more <;> cases more
    exact ⟨rfl,rfl,cell,live,slot⟩
  · rintro ⟨rfl,rfl,cell,live,slot⟩
    apply Runs.bind_normal (show Runs p.δ _ (read p.obj) _ (.ok cell) from .step (.read live) .done)
    rw [slot]; exact .done

theorem continue_iff :
    Runs p.δ h (action p.r p.obj p.other p.record a) m (.ok (.inl t)) ↔
    Continue p h a m t := by
  cases a <;> rw [action,Continue] <;> constructor
  case getIterator.mp =>
    intro run
    obtain ⟨_,it,got,tail⟩ := normal run
    obtain ⟨_,xs,read,last⟩ := normal tail
    obtain rfl := (read_entries read).1
    cases last
    exact ⟨it,xs,⟨got,read⟩,rfl⟩
  case getIterator.mpr =>
    rintro ⟨_,_,⟨got,read⟩,rfl⟩
    exact Runs.bind_normal got (Runs.bind_normal read .done)
  case has.mp =>
    intro run
    obtain ⟨_,_,ask,last⟩ := normal run
    cases last
    exact ⟨_,⟨_,ask,rfl⟩,rfl⟩
  case has.mpr =>
    rintro ⟨_,⟨_,ask,rfl⟩,rfl⟩
    exact Runs.bind_normal ask .done
  case stepIterator.mp =>
    intro run
    obtain ⟨_,value,step,tail⟩ := normal run
    obtain ⟨_,xs,read,last⟩ := normal tail
    obtain rfl := (read_entries read).1
    cases last
    rw [SumProof.take_value] at step
    exact ⟨value,xs,step,read,rfl⟩
  case stepIterator.mpr =>
    rintro ⟨_,_,step,read,rfl⟩
    rw [← SumProof.take_value] at step
    exact Runs.bind_normal step (Runs.bind_normal read .done)
  case closeIterator.mp =>
    intro run
    obtain ⟨_,⟨⟩,close,last⟩ := normal run
    cases last
    exact ⟨close_ok.mp close,rfl⟩
  case closeIterator.mpr =>
    rintro ⟨close,rfl⟩
    exact Runs.bind_normal (close_ok.mpr close) .done
  case createSet.mp =>
    intro run
    obtain ⟨_,_,_,last⟩ := normal run
    cases last
  all_goals intro bad; cases bad

theorem failed_iff :
    Runs p.δ h (action p.r p.obj p.other p.record a) f (.error e) ↔
    Failed p h a f e := by
  cases a <;> rw [action,Failed] <;> constructor
  case getIterator.mp =>
    intro run
    rcases bind_error.mp run with fail|⟨_,_,got,rest⟩
    · exact .inl fail
    rcases bind_error.mp rest with lost|⟨_,_,_,bad⟩
    · exact .inr ⟨_,_,got,lost⟩
    cases bad
  case getIterator.mpr =>
    rintro (fail|⟨_,_,got,lost⟩)
    · exact Runs.bind_abrupt fail
    · exact Runs.bind_normal got (Runs.bind_abrupt lost)
  case has.mp =>
    intro run
    rcases bind_error.mp run with fail|⟨_,_,_,bad⟩
    · exact fail
    cases bad
  case has.mpr => exact fun fail => Runs.bind_abrupt fail
  case stepIterator.mp =>
    intro run
    rw [SumProof.take_value] at run
    rcases bind_error.mp run with fail|⟨_,_,step,rest⟩
    · exact .inl fail
    rcases bind_error.mp rest with lost|⟨_,_,_,bad⟩
    · exact .inr ⟨_,_,step,lost⟩
    cases bad
  case stepIterator.mpr =>
    rw [SumProof.take_value]
    rintro (fail|⟨_,_,step,lost⟩)
    · exact Runs.bind_abrupt fail
    · exact Runs.bind_normal step (Runs.bind_abrupt lost)
  case closeIterator.mp =>
    intro run
    rcases bind_error.mp run with fail|⟨_,_,_,bad⟩
    · exact close_error.mp fail
    cases bad
  case closeIterator.mpr => exact fun fail => Runs.bind_abrupt (close_error.mpr fail)
  case createSet.mp =>
    intro run
    rcases bind_error.mp run with bad|⟨_,_,_,bad⟩
    · change ReferenceRecords.run _ (alloc _) _ _ _ at bad
      rw [ReferenceRecords.run_alloc] at bad
      obtain ⟨_,_,_,eq⟩ := bad
      contradiction
    cases bad
  all_goals intro bad; cases bad

private theorem move_iff :
    Runs p.δ h (body p.r p.obj p.other p.record s) m (.ok (.inl t)) ↔ Move p h s m t := by
  rw [body]
  constructor
  · intro run
    obtain ⟨_,current,seen,tail⟩ := normal run
    obtain rfl := (read_entries seen).1
    exact ⟨current,seen,continue_iff.mp tail⟩
  · rintro ⟨current,seen,go⟩
    exact Runs.bind_normal seen (continue_iff.mpr go)

private theorem halt_iff :
    Runs p.δ h (body p.r p.obj p.other p.record s) f (.error e) ↔ Halt p h s f e := by
  rw [body]
  constructor
  · intro run
    rcases bind_error.mp run with fail|⟨_,current,seen,tail⟩
    · exact .inl fail
    obtain rfl := (read_entries seen).1
    exact .inr ⟨current,seen,failed_iff.mp tail⟩
  · rintro (fail|⟨_,seen,stop⟩)
    · exact Runs.bind_abrupt fail
    · exact Runs.bind_normal seen (failed_iff.mpr stop)

def Interrupted (p : Context) (h : Heap) (s : State) (f : Heap) (e : Abrupt) :=
  ∃ m t, Prefix (Move p) h s m t ∧ Halt p m t f e

theorem interrupted_iff :
    Runs p.δ h (Program.repeatFrom s (body p.r p.obj p.other p.record)) f (.error e) ↔
      Interrupted p h s f e :=
  repeat_error (move := Move p) (fail := Halt p) move_iff halt_iff

/-- Includes errors during the initial GetSetRecord reads, before any
copy and even before the size check. -/
def SetFailure (δ : Dispatch) (r : Realm) (obj : ObjectId) (op : SetOp) (other : Value)
    (h f : Heap) (e : Abrupt) :=
  Runs δ h (interpret (getSetRecord r.options other)) f (.error e) ∨
    ∃ m record, let p : Context := ⟨δ,r,obj,other,record⟩
      Runs δ h (interpret (getSetRecord r.options other)) m (.ok record) ∧
      (Lost p m f e ∨ ∃ xs, Seen p m xs ∧ Interrupted p m (start op xs record.size) f e)

theorem set_iff :
    Runs δ h (setCombine r obj op other) f (.error e) ↔ SetFailure δ r obj op other h f e := by
  rw [CollectionKeys.Combine.indexed,code]
  constructor
  · intro run
    rcases bind_error.mp run with fail|⟨m,record,got,tail⟩
    · exact .inl fail
    refine .inr ⟨_,_,got,?_⟩
    rcases bind_error.mp tail with lost|⟨_,xs,seen,loop⟩
    · exact .inl lost
    obtain rfl := (read_entries seen).1
    exact .inr ⟨xs,seen,interrupted_iff.mp loop⟩
  · rintro (fail|⟨_,_,got,lost|⟨_,seen,stop⟩⟩)
    · exact Runs.bind_abrupt fail
    · exact Runs.bind_normal got (Runs.bind_abrupt lost)
    · exact Runs.bind_normal got (Runs.bind_normal seen (interrupted_iff.mpr stop))

end Ecma262.Runtime.CollectionAbrupt
