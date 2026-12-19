module

public import Ecma262.Runtime.DateAudit.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DateAudit
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h final : Heap} {c : Cell}
  {args : List Value} {field : DateComponent} {tv : Number}

/-- Exactly the arguments consumed by a component setter. The first one
is always converted. Presence is tested before converting later arguments. -/
def inputs (δ : Dispatch) (r : Realm) (field : DateComponent) (args : List Value) :
    Effect DateFn.SetterInput :=
  followed (convert δ r (argument args 0)) fun a =>
  followed (if field.arity ≥ 2 then optional δ r args[1]? else success none) fun b =>
  followed (if field.arity ≥ 3 then optional δ r args[2]? else success none) fun c =>
  followed (if field.arity ≥ 4 then optional δ r args[3]? else success none) fun d =>
  success ⟨a,b,c,d⟩

theorem run_inputs :
    run δ (DateFn.setterInput r field args) = inputs δ r field args := by
  cases field <;>
    simp [DateFn.setterInput,Bind.bind,pure,run_bind,optional_number,run_done,inputs,
      DateComponent.arity,convert,run_coercion]

def setUTC (δ : Dispatch) (r : Realm) (obj : ObjectId) (old : Number)
    (field : DateComponent) (args : List Value) : Effect Value :=
  let time := if field == .fullYear && old.isNaN then Number.zero else old
  followed (inputs δ r field args) fun vs =>
  if time.isNaN then success (.number .nan)
  else followed (extract (DateFn.timeValue time)) fun t =>
    store obj (DateFn.replaceField (DateFn.parts t) field vs)

theorem run_setUTC : run δ (DateFn.setUTC r o tv field args) = setUTC δ r o tv field args := by
  simp only [DateFn.setUTC,Bind.bind,run_bind,run_inputs,setUTC]
  congr 1; funext vs
  repeat' split
  all_goals simp only [pure,run_done,run_bind,run_extract,run_store]

def baseParts (r : Realm) (tv : Number) : DateFn.Parts :=
  if tv.isNaN then LocalDateFn.parts 0 else LocalDateFn.localParts r.timeZone tv

/-- The invalid FullYear fallback is wall time zero, rather than the local
reading of epoch zero. The other setters perform conversion before testing
the captured NaN and have no write in that branch. -/
def setLocal (δ : Dispatch) (r : Realm) (obj : ObjectId) (old : Number)
    (field : DateComponent) (args : List Value) : Effect Value :=
  followed (inputs δ r field args) fun vs =>
  if field == .fullYear then
    localStore r.timeZone obj (DateFn.replaceField (baseParts r old) .fullYear vs)
  else if old.isNaN then success (.number .nan)
  else localStore r.timeZone obj (DateFn.replaceField (LocalDateFn.localParts r.timeZone old) field vs)

private theorem year :
    LocalDateFn.setFullYear r o tv args =
    Program.bind (DateFn.setterInput r .fullYear args) (fun vs =>
      LocalDateFn.storeLocal r.timeZone o (DateFn.replaceField (baseParts r tv) .fullYear vs)) := by
  simp [LocalDateFn.setFullYear,DateFn.setterInput,DateComponent.arity,Bind.bind,Program.bind_assoc,baseParts]
  rfl

theorem run_setLocal :
    run δ (LocalDateFn.set r o tv field args) = setLocal δ r o tv field args := by
  unfold LocalDateFn.set setLocal
  by_cases eq : (field == .fullYear) = true
  · have := beq_iff_eq.mp eq
    subst field
    simp only [eq,ite_true,year,run_bind,run_inputs,run_local]
  · rw [ite_eq_right eq]
    simp only [ite_eq_right eq,Bind.bind,run_bind,run_inputs]
    congr 1; funext vs
    split
    · exact run_done _
    · exact run_local _ _ _

def setYear (δ : Dispatch) (r : Realm) (obj : ObjectId) (old : Number)
    (arg : Value) : Effect Value :=
  let p := baseParts r old
  followed (convert δ r arg) fun n =>
    localStore r.timeZone obj (DateFn.replaceField p .fullYear ⟨Date.makeFullYear n,none,none,none⟩)

theorem run_setYear (v : Value) :
    run δ (LocalDateFn.setYear r o tv v) = setYear δ r o tv v := by
  simp only [LocalDateFn.setYear,Bind.bind,run_bind,run_local,run_coercion,setYear,convert,baseParts]

/-- The receiver starts out invalid. Effects of e.g. a valueOf which
repaired the date are retained, though this call still returns NaN. -/
theorem invalid_set (other : field ≠ .fullYear) :
    setLocal δ r o .nan field args =
      followed (inputs δ r field args) (fun _ => success (.number .nan)) ∧
    setUTC δ r o .nan field args =
      followed (inputs δ r field args) (fun _ => success (.number .nan)) := by
  simp [setLocal,setUTC,other,Number.isNaN]

theorem invalid_result (other : field ≠ .fullYear) (localMode : Bool) :
    (if localMode then setLocal δ r o .nan field args else setUTC δ r o .nan field args)
        h final answer ↔
      (∃ values, inputs δ r field args h final (.ok values) ∧ answer = .ok (.number .nan)) ∨
      (∃ e, inputs δ r field args h final (.error e) ∧ answer = .error e) := by
  rw [(invalid_set other).1,(invalid_set other).2,ite_self]
  simp [followed,success]; grind

end Ecma262.Runtime.DateAudit
