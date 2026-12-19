module

public import Ecma262.Runtime.Finalization.Visits
public import Ecma262.Runtime.ArgumentAudit.Completion

@[expose] public section

namespace Ecma262.Runtime.Finalization
open EnvironmentRecords (required_iff finish_iff)
open CollectionKeys.Methods (write_at)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h m f : Heap} {o : ObjectId} {browser : Bool}
    {c : Cell} {s : FinalizationSlots} {cb : JobCallback} {e : Abrupt}
    {x : Value} {i : Nat} {cell : FinalizationCell}

open ReferenceRecords (run)
open JobSchedule
variable {r : Realm} {out : Outcome Unit}

def report (h : Heap) (v : Value) := {h with cleanupErrors := h.cleanupErrors ++ [v]}

def finish (r : Realm) (result : Outcome Unit) : Program Unit := do
  if let .error e := result then
    Program.issue (.cleanupError (← thrownValue r e))

/-- Host error reporting begins only after a callback fails. Materialize
an internal fault in the registry's realm, but pass a user's thrown
value through unchanged. A return token is outside the Call contract. -/
def Finish (r : Realm) (h : Heap) (result : Outcome Unit) (f : Heap) (answer : Outcome Unit) : Prop :=
  match result with
  | .ok () => f = h ∧ answer = Except.ok ()
  | .error (.thrown x) => f = report h x ∧ answer = Except.ok ()
  | .error (.fault kind) => ∃ obj, h.objects obj = none ∧
    f = report (h.set obj (errorCell (r.errorProto (.native kind)))) (.object obj) ∧ answer = Except.ok ()
  | .error (.returned x) => f = h ∧ answer = Except.error (.returned x)

theorem reported :
    Runs δ h (Program.issue (.cleanupError x)) f out ↔ f = report h x ∧ out = .ok () := by
  constructor
  · intro done
    cases done with
    | step cmd tail => cases tail; exact selection cmd
  · rintro ⟨rfl,rfl⟩; exact .step .cleanupError .done

theorem finish_iff' {result : Outcome Unit} :
    Runs δ h (finish r result) f out ↔ Finish r h result f out := by
  cases result with
  | ok u => exact finish_iff
  | error err =>
    cases err with
    | returned => exact finish_iff
    | thrown => exact reported
    | fault k =>
      simp only [finish,thrownValue,Bind.bind,Program.bind_assoc]
      change Runs _ _ (Program.bind (alloc _) (fun id => Program.issue (.cleanupError (.object id)))) _ _ ↔ _
      change run δ _ h f out ↔ _
      rw [ReferenceRecords.run_bind,ReferenceRecords.run_alloc]
      simp only [ReferenceRecords.followed,ReferenceRecords.allocate,run,reported,Finish]
      constructor
      · rintro (⟨_,_,⟨_,free,rfl,eq⟩,done⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
        exact ⟨_,free,done⟩
      · rintro ⟨obj,free,rfl,rfl⟩
        exact .inl ⟨_,_,⟨_,free,rfl,rfl⟩,rfl,rfl⟩

def JobEffect (δ : Dispatch) (o : ObjectId) (h f : Heap) (out : Outcome Unit) :=
  ∃ c r vs m result, h.objects o = some c ∧ c.realm = some r ∧ Cleanup δ o h vs m result ∧
    Finish r m result f out

theorem job_iff :
    Runs δ h (finalizationJob o) f out ↔ JobEffect δ o h f out := by
  change Runs _ _ (Program.bind (read o) fun c => Program.bind (required c.realm) fun r =>
    Program.bind (cleanupFinalizationRegistry o).capture (finish r)) _ _ ↔ _
  rw [read_cell]
  simp only [required_iff]
  have effect (home : Realm) :
      Runs δ h (Program.bind (cleanupFinalizationRegistry o).capture (finish home)) f out ↔
        ∃ m result, Runs δ h (cleanupFinalizationRegistry o) m result ∧ Finish home m result f out := by
    change run δ _ h f out ↔ _
    rw [ArgumentAudit.run_inspect]
    simp only [ArgumentAudit.inspect,run,finish_iff']
  simp only [effect,cleanup_iff,JobEffect]
  constructor
  · rintro ⟨c,found,r,realm,m,res,⟨vs,walk⟩,endStep⟩
    exact ⟨c,r,vs,m,res,found,realm,walk,endStep⟩
  · rintro ⟨c,r,vs,m,res,found,realm,walk,endStep⟩
    exact ⟨c,found,r,realm,m,res,⟨vs,walk⟩,endStep⟩

def dequeue (h : Heap) (i : Nat) := {h with cleanupJobs := h.cleanupJobs.eraseIdx i}

theorem scheduled {env : JobSchedule.Environment} {a : Agent} {entry done : Heap} :
    RunJobAt env a h (.cleanup o) entry done f ↔
      env.localAgent a ∧ h.contexts = [] ∧
      (∃ i, h.cleanupJobs[i]? = some o ∧
        Runs (env.dispatch a) (dequeue h i) (env.prepare a (.cleanup o)) entry (.ok ())) ∧
      Job.ready (.cleanup o) a entry ∧ JobEffect (env.dispatch a) o entry done (.ok ()) ∧
      Runs (env.dispatch a) done (env.cleanup a (.cleanup o)) f (.ok ()) ∧ f.contexts = [] := by
  constructor
  · intro act
    cases act with
    | run agent idle selected prepare ready invoke leave empty =>
      cases selected with
      | cleanup pending =>
        cases invoke with
        | cleanup go =>
          exact ⟨agent,idle,⟨_,pending,prepare⟩,ready,job_iff.mp go,leave,empty⟩
  · rintro ⟨agent,idle,⟨i,pending,prepare⟩,ready,effect,leave,empty⟩
    exact .run agent idle (.cleanup pending) prepare ready (.cleanup (job_iff.mpr effect)) leave empty

end Ecma262.Runtime.Finalization
