module

public import Ecma262.Runtime.TryAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.TryAudit
open ReferenceRecords
open ArgumentAudit (inspect)
open LoopAudit (reify run_completed)

variable {δ : Dispatch} {r : Realm} {e : Evaluation} {h mid final : Heap}
    {body finish : Statement} {handler : Option (Value → Statement)} {cleanup : Option Statement}
    {out : Outcome Completion} {pending result : Completion} {err : Abrupt}

def thrown (δ : Dispatch) (r : Realm) (e : Evaluation) : Effect Completion :=
  followed (evaluateValue δ r e) fun v => success (.throw v)

theorem run_throw : run δ (throwStatement r e) = thrown δ r e := by
  simp only [throwStatement,Bind.bind,pure,run_bind,run_eval,run_done,thrown]

/-- Expression evaluation, GetValue (including observable conversions
of the property key), then creation of a throw completion. -/
theorem throw_iff :
    Runs δ h (throwStatement r e) final out ↔
      (∃ error, Runs δ h e final (.error error) ∧ out = .error error) ∨
      (∃ mid ref, Runs δ h e mid (.ok ref) ∧
        ((∃ error, valueOf δ r ref mid final (.error error) ∧ out = .error error) ∨
         (∃ value, valueOf δ r ref mid final (.ok value) ∧ out = .ok (.throw value)))) := by
  change run δ _ _ _ _ ↔ _
  rw [run_throw,thrown,evaluateValue,ArgumentAudit.followed_assoc]
  simp only [followed,success,run]
  constructor
  · rintro (⟨mid,ref,first,(⟨_,v,get,rfl,rfl⟩|fail)⟩|fail)
    · exact .inr ⟨_,_,first,.inr ⟨_,get,rfl⟩⟩
    · exact .inr ⟨_,_,first,.inl fail⟩
    · exact .inl fail
  · rintro (fail|⟨_,_,first,(fail|⟨_,get,rfl⟩)⟩)
    · exact .inr fail
    · exact .inl ⟨_,_,first,.inr fail⟩
    · exact .inl ⟨_,_,first,.inl ⟨_,_,get,rfl,rfl⟩⟩

/-- Take Completion of a child evaluation. Internal errors require a
fresh native Error before either catch or finally sees the result. -/
def record (δ : Dispatch) (r : Realm) (p : Statement) : Effect Completion :=
  inspect (run δ p) (reify r)

theorem record_iff :
    record δ r body h final out ↔
      (∃ c, Runs δ h body final (.ok c) ∧ out = .ok c) ∨
      (∃ v, Runs δ h body final (.error (.thrown v)) ∧ out = .ok (.throw v)) ∨
      (∃ v, Runs δ h body final (.error (.returned v)) ∧ out = .ok (.returnValue v)) ∨
      (∃ mid f o, Runs δ h body mid (.error (.fault f)) ∧ mid.objects o = none ∧
        final = mid.set o (errorCell (r.errorProto (.native f))) ∧ out = .ok (.throw (.object o))) := by
  constructor
  · rintro ⟨before,answer,run,save⟩
    rcases answer with (_|_|_)|_
    · obtain ⟨rfl,rfl⟩ := save
      exact .inr (.inr (.inl ⟨_,run,rfl⟩))
    · rcases save with ⟨_,_,⟨_,fresh,rfl,eq⟩,rfl,last⟩|⟨_,⟨_,_,_,eq⟩,_⟩
      · cases eq
        exact .inr (.inr (.inr ⟨_,_,_,run,fresh,rfl,last⟩))
      · contradiction
    · obtain ⟨rfl,rfl⟩ := save
      exact .inr (.inl ⟨_,run,rfl⟩)
    · obtain ⟨rfl,rfl⟩ := save
      exact .inl ⟨_,run,rfl⟩
  · rintro (⟨_,run,rfl⟩|⟨_,run,rfl⟩|⟨_,run,rfl⟩|⟨_,_,o,run,fresh,rfl,rfl⟩)
    · exact ⟨_,_,run,rfl,rfl⟩
    · exact ⟨_,_,run,rfl,rfl⟩
    · exact ⟨_,_,run,rfl,rfl⟩
    · exact ⟨_,_,run,.inl ⟨_,_,⟨o,fresh,rfl,rfl⟩,rfl,rfl⟩⟩

def handle (δ : Dispatch) (r : Realm) (handler : Option (Value → Statement))
    (c : Completion) : Effect Completion :=
  match c,handler with
  | .throw v,some catcher => record δ r (catcher v)
  | _,_ => success c

def select (previous : Completion) : Completion → Completion
  | .normal _ => previous
  | c => c

def close (δ : Dispatch) (r : Realm) (cleanup : Option Statement)
    (previous : Completion) : Effect Completion :=
  match cleanup with
  | none => success (previous.updateEmpty .undefined)
  | some p => followed (record δ r p) fun c => success ((select previous c).updateEmpty .undefined)

def execution (δ : Dispatch) (r : Realm) (body : Statement)
    (handler : Option (Value → Statement)) (cleanup : Option Statement) : Effect Completion :=
  followed (record δ r body) fun block =>
    followed (handle δ r handler block) (close δ r cleanup)

theorem run_try :
    run δ (tryStatement r body handler cleanup) = execution δ r body handler cleanup := by
  simp only [tryStatement,Bind.bind,pure,run_bind,run_completed,execution,record]
  congr 1
  funext block
  have eq : finallyResult = select := by funext old c; cases c <;> rfl
  cases block <;> cases handler <;> cases cleanup <;>
    simp only [handle,record,eq,run_bind,run_completed,run_done] <;> rfl

theorem record_error : ¬record δ r body h final (.error error) := by
  rw [record_iff]
  simp

theorem handle_error : ¬handle δ r handler pending h final (.error error) := by
  cases handler <;> cases pending <;> first | exact record_error | simp [handle,success]

/-- Both directions, specifying the order and input heaps of all
executed children. The handler is selected only on throw. A normal
finally value is ignored, even if the pending result is empty. -/
theorem try_iff :
    Runs δ h (tryStatement r body handler cleanup) final out ↔
      ∃ first block next previous, record δ r body h first (.ok block) ∧
        handle δ r handler block first next (.ok previous) ∧
        match cleanup with
        | none => final = next ∧ out = .ok (previous.updateEmpty .undefined)
        | some p => ∃ c, record δ r p next final (.ok c) ∧
            out = .ok ((select previous c).updateEmpty .undefined) := by
  change run δ _ _ _ _ ↔ _
  rw [run_try,execution]
  constructor
  · rintro (⟨_,block,first,(⟨_,prev,next,rest⟩|⟨_,bad,_⟩)⟩|⟨_,bad,_⟩)
    · refine ⟨_,block,_,prev,first,next,?_⟩
      cases cleanup with
      | none => exact rest
      | some p =>
        rcases rest with ⟨_,_,done,rfl,last⟩|⟨_,bad,_⟩
        · exact ⟨_,done,last⟩
        · exact False.elim (record_error bad)
    · exact False.elim (handle_error bad)
    · exact False.elim (record_error bad)
  · rintro ⟨_,_,_,_,first,next,rest⟩
    refine .inl ⟨_,_,first,.inl ⟨_,_,next,?_⟩⟩
    cases cleanup with
    | none => exact rest
    | some p =>
      obtain ⟨_,done,last⟩ := rest
      exact .inl ⟨_,_,done,rfl,last⟩

theorem never_empty (proof : Runs δ h (tryStatement r body handler cleanup) final out) :
    ∃ c v, out = .ok c ∧ c.value = some v := by
  obtain ⟨_,_,_,_,_,_,last⟩ := try_iff.mp proof
  cases cleanup with
  | none => exact ⟨_,_,last.2,Completion.update_fills ..⟩
  | some p =>
    obtain ⟨_,_,last⟩ := last
    exact ⟨_,_,last,Completion.update_fills ..⟩

theorem finally_normal (done : record δ r finish h final (.ok (.normal value))) :
    close δ r (some finish) pending h final (.ok (pending.updateEmpty .undefined)) :=
  .inl ⟨_,_,done,rfl,rfl⟩

theorem finally_abrupt (done : record δ r finish h final (.ok result))
    (abrupt : ∀ v, result ≠ .normal v) :
    close δ r (some finish) pending h final (.ok (result.updateEmpty .undefined)) := by
  refine .inl ⟨_,_,done,rfl,?_⟩
  cases result <;> first | rfl | exact False.elim (abrupt _ rfl)

end Ecma262.Runtime.TryAudit
