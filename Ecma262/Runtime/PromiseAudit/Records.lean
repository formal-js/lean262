module

public import Ecma262.Runtime.PromiseAudit.Dispatch
public import Ecma262.Runtime.ArgumentAudit.Spread

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {id : RecordId} {data : PromiseRecord}
    {promise : ObjectId} {x y : Value}

def store (h : Heap) (id : RecordId) (p : PromiseRecord) : Heap :=
  {h with promiseRecords := fun j => if j = id then some p else h.promiseRecords j}

theorem stored (h : Heap) (id : RecordId) (p : PromiseRecord) :
    (store h id p).promiseRecords id = some p := by simp only [store,ite_true]

def fresh (p : PromiseRecord) : Effect RecordId := fun h final out =>
  ∃ recId, h.promiseRecords recId = none ∧ final = store h recId p ∧ out = .ok recId

def lookup (id : RecordId) : Effect PromiseRecord := fun h final out =>
  ∃ p, h.promiseRecords id = some p ∧ final = h ∧ out = .ok p

def update (id : RecordId) (p : PromiseRecord) : Effect Unit := fun h final out =>
  ∃ old, h.promiseRecords id = some old ∧ final = store h id p ∧ out = .ok ()

private def recordPost : {α : Type} → Command α → Effect α
  | _, .newRecord p => fresh p
  | _, .readRecord i => lookup i
  | _, .writeRecord i p => update i p
  | _, _ => fun _ _ _ => True

private theorem record_law {cmd : Command α} (step : Executes δ h cmd f out) :
    recordPost cmd h f out := by
  cases step <;> try exact True.intro
  case newRecord free => exact ⟨_,free,rfl,rfl⟩
  case readRecord found => exact ⟨_,found,rfl,rfl⟩
  case writeRecord found => exact ⟨_,found,rfl,rfl⟩

theorem run_new : run δ (newRecord data) = fresh data := by
  funext h f out
  apply propext
  constructor
  · intro ran
    cases ran with
    | step cmd tail => cases tail; exact record_law cmd
  · rintro ⟨_,free,rfl,rfl⟩
    exact .step (.newRecord free) .done

theorem run_lookup : run δ (readRecord id) = lookup id := by
  funext h f out
  apply propext
  constructor
  · intro ran
    cases ran with
    | step cmd tail => cases tail; exact record_law cmd
  · rintro ⟨_,found,rfl,rfl⟩
    exact .step (.readRecord found) .done

theorem run_update : run δ (writeRecord id data) = update id data := by
  funext h f out
  apply propext
  constructor
  · intro ran
    cases ran with
    | step cmd tail => cases tail; exact record_law cmd
  · rintro ⟨_,found,rfl,rfl⟩
    exact .step (.writeRecord found) .done

theorem read_bind (found : h.promiseRecords id = some data) (k : PromiseRecord → Program α)
    {out : Outcome α} :
    Runs δ h (Program.bind (readRecord id) k) f out ↔ Runs δ h (k data) f out := by
  change run δ _ _ _ _ ↔ _
  rw [run_bind,run_lookup]
  constructor
  · rintro (⟨_,_,⟨_,here,rfl,eq⟩,tail⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq; cases found.symm.trans here; exact tail
    · contradiction
  · intro tail; exact .inl ⟨_,_,⟨_,found,rfl,rfl⟩,tail⟩

theorem write_bind (found : h.promiseRecords id = some data) (new : PromiseRecord)
    (k : Unit → Program α) {out : Outcome α} :
    Runs δ h (Program.bind (writeRecord id new) k) f out ↔
      Runs δ (store h id new) (k ()) f out := by
  change run δ _ _ _ _ ↔ _
  rw [run_bind,run_update]
  constructor
  · rintro (⟨_,_,⟨_,_,rfl,eq⟩,tail⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq; exact tail
    · contradiction
  · intro tail; exact .inl ⟨_,_,⟨_,found,rfl,rfl⟩,tail⟩

theorem executor (found : h.promiseRecords id = some (.executor x y)) (a b : Value)
    {out : Outcome Value} :
    Runs δ h (promiseCapabilityExecutor id a b) f out ↔
      if x = .undefined ∧ y = .undefined then
        f = store h id (.executor a b) ∧ out = .ok .undefined
      else f = h ∧ out = .error (.fault .typeError) := by
  unfold promiseCapabilityExecutor
  simp only [Bind.bind,read_bind found]
  by_cases hx : x = .undefined
  · by_cases hy : y = .undefined
    · simp only [hx,hy,ne_eq,not_true_eq_false,ite_false,and_self,ite_true]
      subst x y
      rw [write_bind found]
      exact EnvironmentRecords.finish_iff
    · simp only [hx,hy,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true,and_false]
      exact EnvironmentRecords.finish_iff
  · simp only [hx,ne_eq,not_false_eq_true,ite_true,false_and,ite_false]
    exact EnvironmentRecords.finish_iff

/-- Two undefined arguments do not consume the opportunity to provide
the pair. Either non-undefined argument closes it, even a non-callable one. -/
theorem retry (found : h.promiseRecords id = some (.executor .undefined .undefined)) (a b : Value) :
    let mid := store h id (.executor .undefined .undefined)
    Runs δ h (promiseCapabilityExecutor id .undefined .undefined) mid (.ok .undefined) ∧
      Runs δ mid (promiseCapabilityExecutor id a b) (store mid id (.executor a b)) (.ok .undefined) := by
  intro mid
  exact ⟨(executor found _ _).mpr (by simp [mid]),
    (executor (stored h id (.executor .undefined .undefined)) _ _).mpr (by simp [mid])⟩

theorem repeat_resolution (found : h.promiseRecords id = some (.once none)) (reject : Bool)
    (v : Value) {out : Outcome Value} :
    Runs δ h (promiseResolvingFunction r id reject v) f out ↔
      f = h ∧ out = .ok .undefined := by
  unfold promiseResolvingFunction
  simp only [Bind.bind,read_bind found]
  exact EnvironmentRecords.finish_iff

/-- The shared reference has already been cleared in the initial heap
of the settlement computation, including before accessing a thenable. -/
theorem first_resolution (found : h.promiseRecords id = some (.once (some promise))) (reject : Bool)
    (v : Value) {out : Outcome Value} :
    Runs δ h (promiseResolvingFunction r id reject v) f out ↔
      followed (if reject then run δ (rejectPromise r promise v)
        else run δ (resolvePromiseValue r promise v))
        (fun _ => success Value.undefined) (store h id (.once none)) f out := by
  unfold promiseResolvingFunction
  simp only [Bind.bind,read_bind found,write_bind found]
  change run δ _ _ _ _ ↔ _
  cases reject <;> simp only [pure,run_bind,run_done,Bool.false_eq_true,ite_false,ite_true]

end Ecma262.Runtime.PromiseAudit
