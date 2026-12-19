module

public import Ecma262.Runtime.DateAudit.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DateAudit
open ReferenceRecords
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn o : ObjectId} {c : Cell}
  {args : List Value} {old : Number} {localMode : Bool} {field : DateComponent}

local notation "dispatch" => ecmaDispatch initial opts host policy

def setter (localMode : Bool) (field : DateComponent) : Operation :=
  if localMode then .zone (.set field) else .standard (.setUTC field)

/-- A missing instant is distinct from a computed NaN. The former gives
no execution, the latter stores an invalid date. The old-NaN early return
leaves the post-conversion DateValue untouched. -/
inductive Update where
  | skip
  | change (unclipped : Number)
  | missing

def Update.effect (o : ObjectId) : Update → Effect Value
  | .skip => success (.number .nan)
  | .change n => store o n
  | .missing => unavailable

def update (r : Realm) (old : Number) (localMode : Bool) (field : DateComponent)
    (v : DateFn.SetterInput) : Update :=
  if old.isNaN && field != .fullYear then .skip
  else if localMode then
    let wall := DateFn.replaceField (baseParts r old) field v
    match TimeZone.utc? r.timeZone wall with
    | some n => .change n
    | none => .missing
  else
    let tv := if old.isNaN then Number.zero else old
    match DateFn.timeValue tv with
    | some t => .change (DateFn.replaceField (DateFn.parts t) field v)
    | none => .missing

private theorem project (a : Option α) (f : α → Effect Value) :
    followed (extract a) f = (match a with | none => unavailable | some x => f x) := by
  funext h g out
  rw [propext (extracted a f)]
  cases a <;> simp [unavailable]

private theorem local_update (r : Realm) (o : ObjectId) (wall : Number) :
    localStore r.timeZone o wall =
    (match TimeZone.utc? r.timeZone wall with
    | some n => Update.change n
    | none => Update.missing).effect o := by
  rw [localStore,project]
  cases TimeZone.utc? r.timeZone wall <;> rfl

private theorem utc_update (o : ObjectId) (a : Option Date.Time) (field : DateComponent)
    (v : DateFn.SetterInput) :
    followed (extract a) (fun t => store o (DateFn.replaceField (DateFn.parts t) field v)) =
      (match a with
      | some t => Update.change (DateFn.replaceField (DateFn.parts t) field v)
      | none => Update.missing).effect o := by
  rw [project]
  cases a <;> rfl

theorem update_eq (δ : Dispatch) (r : Realm) (o : ObjectId) (old : Number)
    (field : DateComponent) (args : List Value) (localMode : Bool) :
    (if localMode then setLocal δ r o old field args else setUTC δ r o old field args) =
    followed (inputs δ r field args) (fun v => (update r old localMode field v).effect o) := by
  cases localMode
  · simp only [Bool.false_eq_true,ite_false,setUTC]
    congr 1; funext v
    by_cases year : field = .fullYear
    · subst field
      cases z : old.isNaN <;>
        simp [update,z,show Number.zero.isNaN = false from rfl,utc_update]
    · cases z : old.isNaN <;> simp [update,year,z,utc_update]
      rfl
  · simp only [ite_true,setLocal]
    congr 1; funext v
    by_cases year : field = .fullYear
    · subst field
      simpa [update] using local_update r o
        (DateFn.replaceField (baseParts r old) .fullYear v)
    · cases z : old.isNaN <;> simp [year,z,update,baseParts,local_update]
      rfl

theorem Linked.setter_iff (link : Linked r h (setter localMode field) fn) (live : h.objects o = some c)
    (slot : c.dateValue = some old) :
    Runs dispatch h (call (.object fn) (.object o) args) final (.ok value) ↔
    ∃ mid v last, inputs dispatch r field args (enter h r fn) mid (.ok v) ∧
      (update r old localMode field v).effect o mid last (.ok value) ∧
      final = {last with contexts := h.contexts} := by
  have start : (enter h r fn).objects o = some c := live
  have eq (last : Heap) :
      action dispatch r (.object o) args (setter localMode field) (enter h r fn) last (.ok value) ↔
      followed (inputs dispatch r field args) (fun v =>
        (update r old localMode field v).effect o) (enter h r fn) last (.ok value) := by
    rw [← update_eq]
    cases localMode <;> exact snapshot start slot
  rw [link.normal_iff]
  simp only [eq,followed_ok]
  exact ⟨fun ⟨last,⟨mid,v,inps,store⟩,done⟩ => ⟨mid,v,last,inps,store,done⟩,
    fun ⟨mid,v,last,inps,store,done⟩ => ⟨last,⟨mid,v,inps,store⟩,done⟩⟩

theorem Linked.invalid (link : Linked r h (setter localMode field) fn) (live : h.objects o = some c)
    (slot : c.dateValue = some .nan) (other : field ≠ .fullYear) :
    Runs dispatch h (call (.object fn) (.object o) args) final (.ok value) ↔
    ∃ mid v, inputs dispatch r field args (enter h r fn) mid (.ok v) ∧
      value = .number .nan ∧ final = {mid with contexts := h.contexts} := by
  rw [link.setter_iff live slot]
  simp only [show ∀ v, update r .nan localMode field v = .skip from
    fun _ => by simp [update,Number.isNaN,other],Update.effect,success,Except.ok.injEq]
  exact ⟨fun ⟨m,v,_,inps,⟨rfl,eq⟩,done⟩ => ⟨m,v,inps,eq,done⟩,
    fun ⟨m,v,inps,eq,done⟩ => ⟨m,v,m,inps,⟨rfl,eq⟩,done⟩⟩

end Ecma262.Runtime.DateAudit
