module

public import Ecma262.Runtime.DestructuringAudit.Iterator
public import Ecma262.Runtime.ZipAudit.Close

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open DestructuringAudit (cleanup returnMethod run_returnMethod)
set_option maxRecDepth 8192

variable {δ : Dispatch} {it : IteratorRecord} {r : Realm} {h f : Heap}

theorem run_cleanup : run δ (ZipAudit.closing r it) = cleanup δ it := by
  simp only [ZipAudit.closing,cleanup,Bind.bind,pure,run_bind,run_returnMethod]
  apply congrArg (followed _)
  funext fn
  cases fn <;> simp only [run_bind,run_call,run_done]

def close (δ : Dispatch) (it : IteratorRecord) (pending : Outcome α) : Effect α :=
  fun h f out => ∃ reply, cleanup δ it h f reply ∧ out = IteratorRecord.closeDecision pending reply

theorem run_close (pending : Outcome α) :
    run δ (it.close r pending) = close δ it pending := by
  change run δ (Program.bind (ZipAudit.closing r it).capture fun answer =>
    Program.endWith (IteratorRecord.closeDecision pending answer)) = _
  rw [ArgumentAudit.run_inspect,run_cleanup]
  funext h f out
  apply propext
  simp only [ArgumentAudit.inspect,run,EnvironmentRecords.finish_iff,close]
  constructor
  · rintro ⟨_,_,act,rfl,rfl⟩; exact ⟨_,act,rfl⟩
  · rintro ⟨_,act,rfl⟩; exact ⟨_,_,act,rfl,rfl⟩

theorem normal_ok {v x : α} :
    close δ it (.ok v) h f (.ok x) ↔ x = v ∧
      (cleanup δ it h f (.ok none) ∨ ∃ o, cleanup δ it h f (.ok (some (.object o)))) := by
  constructor
  · rintro ⟨_|(_|a),act,eq⟩
    · cases eq
    · cases eq; exact ⟨rfl,.inl act⟩
    · cases a <;> cases eq; exact ⟨rfl,.inr ⟨_,act⟩⟩
  · rintro ⟨rfl,act|⟨_,act⟩⟩ <;> exact ⟨_,act,rfl⟩

theorem normal_error {v : α} :
    close δ it (.ok v) h f (.error err) ↔
      cleanup δ it h f (.error err) ∨
      ∃ a, cleanup δ it h f (.ok (some a)) ∧ a.kind ≠ .object ∧ err = .fault .typeError := by
  constructor
  · rintro ⟨_|(_|a),act,eq⟩
    · cases eq; exact .inl act
    · cases eq
    · cases a <;> cases eq <;> exact .inr ⟨_,act,by simp [Value.kind],rfl⟩
  · rintro (act|⟨_,act,primitive,rfl⟩)
    · exact ⟨_,act,rfl⟩
    · exact ⟨_,act,(IteratorRecord.close_requires_object _ _ primitive).symm⟩

theorem pending_throw {out : Outcome α} :
    close δ it (.error (.thrown v)) h f out ↔
      out = .error (.thrown v) ∧ ∃ reply, cleanup δ it h f reply := by
  simp only [close,IteratorRecord.close_preserves_throw,exists_and_left,and_comm]

end Ecma262.Runtime.IteratorVisitAudit
