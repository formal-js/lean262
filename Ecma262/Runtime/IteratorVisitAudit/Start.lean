module

public import Ecma262.Runtime.IteratorVisitAudit.Close
public import Ecma262.Runtime.IteratorVisitAudit.Counter
public import Ecma262.Runtime.ObjectGrouping.Base
public import Ecma262.Runtime.ForOfAudit.Head
public import Ecma262.Runtime.IteratorEager

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open ForOfAudit (fromObject run_direct)
open IteratorFn (initial withCallback)
open DestructuringAudit (cleanup)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {it : IteratorRecord} {r : Realm} {h f : Heap}
  {obj : ObjectId} {recv cb : Value} {err : Abrupt}

/-- The early error is materialized before looking up return. Cleanup
uses the temporary record and does not read next. -/
def invalid (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect IteratorRecord :=
  fun h f out => ∃ e, h.objects e = none ∧ out = .error (.thrown (.object e)) ∧
    ∃ reply, cleanup δ (initial obj) (h.set e (errorCell (r.errorProto (.native .typeError)))) f reply

theorem run_invalid :
    run δ (closeWithError r (initial obj) .typeError) = invalid δ r obj := by
  funext h f out
  apply propext
  rw [run,SumProof.close_error_iff]
  unfold invalid
  refine exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine exists_congr fun _ => ?_
  rw [←run_cleanup (r := r)]
  rfl

def start (δ : Dispatch) (r : Realm) (recv cb : Value) : Effect IteratorRecord :=
  match recv with
  | .object obj => followed (slot Cell.callable cb) fun ok =>
    if ok then fromObject δ obj else invalid δ r obj
  | _ => ReferenceRecords.failure .typeError

theorem run_start : run δ (withCallback r recv cb) = start δ r recv cb := by
  cases recv <;> simp only [withCallback,start,requireObject,Bind.bind,run_bind,run_done,
    run_raise,followed_failure,followed_success,run_callable]
  apply congrArg (followed _)
  funext ok
  cases ok
  · exact run_invalid
  · exact run_direct _

theorem callable {out : Outcome Bool} :
    slot Cell.callable cb h f out ↔
      f = h ∧ match cb with
      | .object fn => ∃ cell, h.objects fn = some cell ∧ out = .ok cell.callable
      | _ => out = .ok false := by
  cases cb <;> try rfl
  simp only [slot,followed,success,objectSlot]
  constructor
  · rintro (⟨_,_,⟨_,live,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq; exact ⟨rfl,_,live,rfl⟩
    · cases eq
  · rintro ⟨rfl,_,live,rfl⟩
    exact .inl ⟨_,_,⟨_,live,rfl,rfl⟩,rfl,rfl⟩

theorem callback {out : Outcome Bool}
    (observed : slot Cell.callable cb h f out) : f = h ∧ ∃ b, out = .ok b := by
  obtain ⟨rfl,read⟩ := callable.mp observed
  refine ⟨rfl,?_⟩
  cases cb <;> first | exact ⟨false,read⟩ | obtain ⟨_,_,eq⟩ := read; exact ⟨_,eq⟩

/-- With a callable argument there is a single next-property lookup.
It need not return a callable value. The check is part of stepping. -/
theorem start_ok :
    start δ r recv cb h f (.ok it) ↔
      ∃ obj next, recv = .object obj ∧ slot Cell.callable cb h h (.ok true) ∧
        method δ obj (.get (key "next") (.object obj)) h f (.ok next) ∧
        it = ⟨obj,next,false⟩ := by
  cases recv <;> try (simp [start,ReferenceRecords.failure]; done)
  rw [start,followed_ok]
  constructor
  · rintro ⟨mid,b,check,rest⟩
    obtain ⟨rfl,_⟩ := callback check
    cases b
    · obtain ⟨_,_,eq,_⟩ := rest
      cases eq
    · obtain ⟨_,_,get,rfl,eq⟩ := followed_ok.mp rest
      exact ⟨_,_,rfl,check,get,Except.ok.inj eq⟩
  · rintro ⟨_,_,eq,check,get,rfl⟩
    cases eq
    exact ⟨_,true,check,.inl ⟨_,_,get,rfl,rfl⟩⟩

theorem start_error :
    start δ r (.object obj) cb h f (.error err) ↔
      (slot Cell.callable cb h h (.ok false) ∧ invalid δ r obj h f (.error err)) ∨
      (slot Cell.callable cb h h (.ok true) ∧
        method δ obj (.get (key "next") (.object obj)) h f (.error err)) := by
  rw [start,followed_error]
  constructor
  · rintro (bad|⟨mid,b,check,rest⟩)
    · obtain ⟨_,_,eq⟩ := callback bad; cases eq
    obtain ⟨rfl,_⟩ := callback check
    cases b
    · exact .inl ⟨check,rest⟩
    · rcases followed_error.mp rest with bad|⟨_,_,_,_,eq⟩
      · exact .inr ⟨check,bad⟩
      · cases eq
  · rintro (⟨check,bad⟩|⟨check,bad⟩)
    · exact .inr ⟨_,false,check,bad⟩
    · exact .inr ⟨_,true,check,.inr ⟨_,bad,rfl⟩⟩

end Ecma262.Runtime.IteratorVisitAudit
