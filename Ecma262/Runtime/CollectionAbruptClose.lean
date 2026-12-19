module

public import Ecma262.Runtime.CollectionAbruptBase

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CollectionAbrupt
open Collections CollectionKeys CollectionOrder

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {h m f : Heap}
    {e : Abrupt} {out : Outcome Unit}

/-- The short-circuit branches of isDisjointFrom and isSupersetOf pass a
normal unused value to IteratorClose. -/
private theorem close_iff :
    Runs δ h (it.close r (.ok ())) f out ↔
      ∃ answer, Runs δ h (ZipAudit.closing r it) f answer ∧
        out = IteratorRecord.closeDecision (.ok ()) answer := by
  change Runs δ h (Program.bind (ZipAudit.closing r it).capture fun answer =>
    Program.endWith (IteratorRecord.closeDecision (.ok ()) answer)) f out ↔ _
  rw [ZipAudit.inspect_iff]
  simp only [EnvironmentRecords.finish_iff]
  constructor
  · rintro ⟨_,_,run,rfl,rfl⟩; exact ⟨_,run,rfl⟩
  · rintro ⟨_,run,rfl⟩; exact ⟨_,_,run,rfl,rfl⟩

def GetReturn (r : Realm) (it : IteratorRecord) :=
  getMethod r (.object it.iterator) (key "return")

def InvokeReturn (it : IteratorRecord) (method : ObjectId) :=
  call (.object method) (.object it.iterator)

def CloseError (δ : Dispatch) (r : Realm) (it : IteratorRecord)
    (h f : Heap) (e : Abrupt) : Prop :=
  Runs δ h (GetReturn r it) f (.error e) ∨
  ∃ m method, Runs δ h (GetReturn r it) m (.ok (some method)) ∧
    (Runs δ m (InvokeReturn it method) f (.error e) ∨
     ∃ v, Runs δ m (InvokeReturn it method) f (.ok v) ∧
        v.kind ≠ .object ∧ e = .fault .typeError)

def CloseOk (δ : Dispatch) (r : Realm) (it : IteratorRecord) (h f : Heap) : Prop :=
  Runs δ h (GetReturn r it) f (.ok none) ∨
  ∃ m method id, Runs δ h (GetReturn r it) m (.ok (some method)) ∧
    Runs δ m (InvokeReturn it method) f (.ok (.object id))

private theorem cleanup_error :
    Runs δ h (ZipAudit.closing r it) f (.error e) ↔
    Runs δ h (GetReturn r it) f (.error e) ∨
      ∃ m method, Runs δ h (GetReturn r it) m (.ok (some method)) ∧
        Runs δ m (InvokeReturn it method) f (.error e) := by
  rw [ZipAudit.closing]
  constructor
  · intro run
    rcases bind_error.mp run with fail|⟨m,_|method,got,tail⟩
    · exact .inl fail
    · cases tail
    · rcases bind_error.mp tail with fail|⟨_,_,_,bad⟩
      · exact .inr ⟨m,method,got,fail⟩
      · cases bad
  · rintro (fail|⟨m,method,got,fail⟩)
    · exact Runs.bind_abrupt fail
    · exact Runs.bind_normal got (Runs.bind_abrupt fail)

private theorem cleanup_ok {value : Option Value} :
    Runs δ h (ZipAudit.closing r it) f (.ok value) ↔
    (value = none ∧ Runs δ h (GetReturn r it) f (.ok none)) ∨
      ∃ m method v, value = some v ∧ Runs δ h (GetReturn r it) m (.ok (some method)) ∧
        Runs δ m (InvokeReturn it method) f (.ok v) := by
  rw [ZipAudit.closing]
  constructor
  · intro run
    obtain ⟨m,_|method,got,tail⟩ := normal run
    · cases tail; exact .inl ⟨rfl,got⟩
    · obtain ⟨_,v,invoke,last⟩ := normal tail
      cases last
      exact .inr ⟨m,method,v,rfl,got,invoke⟩
  · rintro (⟨rfl,got⟩|⟨_,_,_,rfl,got,invoke⟩)
    · exact Runs.bind_normal got .done
    · exact Runs.bind_normal got (Runs.bind_normal invoke .done)

theorem close_error :
    Runs δ h (it.close r (.ok ())) f (.error e) ↔ CloseError δ r it h f e := by
  rw [close_iff]
  constructor
  · rintro ⟨err|v,run,eq⟩
    · cases eq
      rcases cleanup_error.mp run with fail|⟨_,_,got,fail⟩
      · exact .inl fail
      · exact .inr ⟨_,_,got,.inl fail⟩
    · rcases cleanup_ok.mp run with ⟨rfl,_⟩ | ⟨_,_,value,rfl,got,invoke⟩
      · cases eq
      refine .inr ⟨_,_,got,.inr ⟨value,invoke,?_⟩⟩
      cases value <;> cases eq <;> exact ⟨by simp [Value.kind],rfl⟩
  · rintro (fail|⟨m,method,got,fail|⟨v,invoke,primitive,rfl⟩⟩)
    · exact ⟨.error e,cleanup_error.mpr (.inl fail),rfl⟩
    · exact ⟨.error e,cleanup_error.mpr (.inr ⟨_,_,got,fail⟩),rfl⟩
    · exact ⟨.ok (some v),cleanup_ok.mpr (.inr ⟨_,_,v,rfl,got,invoke⟩),
        (IteratorRecord.close_requires_object () v primitive).symm⟩

theorem close_ok :
    Runs δ h (it.close r (.ok ())) f (.ok ()) ↔ CloseOk δ r it h f := by
  rw [close_iff]
  constructor
  · rintro ⟨err|v,run,eq⟩
    · cases eq
    rcases cleanup_ok.mp run with ⟨rfl,got⟩ | ⟨_,_,value,rfl,got,invoke⟩
    · exact .inl got
    cases value <;> cases eq
    exact .inr ⟨_,_,_,got,invoke⟩
  · rintro (got|⟨m,method,id,got,invoke⟩)
    · exact ⟨.ok none,cleanup_ok.mpr (.inl ⟨rfl,got⟩),rfl⟩
    · exact ⟨.ok (some (.object id)),cleanup_ok.mpr (.inr ⟨_,_,_,rfl,got,invoke⟩),rfl⟩

/-- A primitive return is rejected after the method's effects. The fault
is then materialized in the built-in realm, in the resulting heap. -/
theorem primitive_return {method id : ObjectId} {v : Value}
    (got : Runs δ h (GetReturn r it) m (.ok (some method)))
    (called : Runs δ m (InvokeReturn it method) f (.ok v))
    (primitive : v.kind ≠ .object) (fresh : f.objects id = none) :
    Runs δ h (exposeThrow r (it.close r (.ok ())))
      (f.set id (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object id))) :=
  Runs.expose_fault r (close_error.mpr (.inr ⟨_,_,got,.inr ⟨v,called,primitive,rfl⟩⟩)) fresh

end Ecma262.Runtime.CollectionAbrupt
