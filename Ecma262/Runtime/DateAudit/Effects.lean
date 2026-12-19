module

public import Ecma262.Runtime.ReferenceRecords.Private
public import Ecma262.Runtime.OperatorsAudit.Coercion
public import Ecma262.Runtime.TemplateAudit.Untagged
public import Ecma262.Runtime.DateParse
public import Ecma262.Runtime.LocaleFormat

@[expose] public section

namespace Ecma262.Runtime.DateAudit
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h final : Heap} {c : Cell}

def verify : Value → Effect (ObjectId × Number)
  | .object obj => followed (objectSlot obj) fun objCell =>
    match objCell.dateValue with
    | none => failure .typeError
    | some value => success (obj,value)
  | _ => failure .typeError

theorem run_verify (recv : Value) : run δ (DateFn.requireDate recv) = verify recv := by
  cases recv <;> first | exact run_raise _ | skip
  case object obj =>
    change run δ (Program.bind (read obj) _) = _
    rw [run_bind,run_read,verify]
    congr 1; funext cell
    cases cell.dateValue <;> first | exact run_done _ | exact run_raise _

theorem snapshot (live : h.objects o = some c) (slot : c.dateValue = some tv)
    {next : ObjectId × Number → Effect α} :
    followed (verify (.object o)) next h final result ↔ next (o,tv) h final result := by
  have eq : verify (.object o) h = success (o,tv) h := by
    funext m res
    simp only [verify,object_at live,slot]
  simp only [followed,eq]
  exact Iff.of_eq (congrFun (congrFun (congrFun (followed_success (o,tv) next) h) final) result)

theorem wrong (live : h.objects o = some c) (missing : c.dateValue = none)
    {next : ObjectId × Number → Effect α} :
    followed (verify (.object o)) next h final result ↔ failure .typeError h final result := by
  have eq : verify (.object o) h = failure .typeError h := by
    funext m res
    simp only [verify,object_at live,missing]
  simp only [followed,eq]
  exact Iff.of_eq (congrFun (congrFun (congrFun (followed_failure .typeError next) h) final) result)

def extract (s : Option α) : Effect α := fun h g out => ∃ v, s = some v ∧ g = h ∧ out = .ok v

theorem run_extract (s : Option α) : run δ (required s) = extract s := by
  funext h g out; apply propext
  constructor
  · intro p; exact EnvironmentRecords.issued p
  · rintro ⟨v,rfl,rfl,rfl⟩; exact .step .resolve .done

theorem extracted (s : Option α) (next : α → Effect β) :
    followed (extract s) next h final result ↔ ∃ v, s = some v ∧ next v h final result := by
  simp [followed,extract]; grind

def convert (δ : Dispatch) (r : Realm) (v : Value) : Effect Number :=
  coercion δ (toNumber r.options v)

def optional (δ : Dispatch) (r : Realm) (v : Option Value) : Effect (Option Number) :=
  match v with
  | none => success none
  | some x => followed (convert δ r x) fun n => success (some n)

theorem optional_number (r : Realm) (args : List Value) (i : Nat) :
    run δ (DateFn.optionalNumber r args i) = optional δ r args[i]? := by
  cases eq : args[i]? <;>
    simp only [DateFn.optionalNumber,eq,optional,convert,Bind.bind,pure,run_bind,run_done,run_coercion]

/-- The old time is captured by verify. The cell being updated here is
read afresh after all conversions, preserving intervening property writes. -/
def store (o : ObjectId) (raw : Number) : Effect Value := fun h final out =>
  ∃ c, h.objects o = some c ∧ final = h.set o {c with dateValue := some (Date.timeClip raw)} ∧
    out = .ok (.number (Date.timeClip raw))

theorem run_store (o : ObjectId) (raw : Number) :
    run δ (DateFn.store o raw) = store o raw := by
  simp only [DateFn.store,Bind.bind,pure,run_bind,run_done,run_read,run_write]
  funext h final out; apply propext
  simp only [followed,objectSlot,writeSlot,success,store]
  constructor
  · rintro (⟨_,c,⟨cell,found,rfl,eq⟩,rest⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq
      rcases rest with ⟨_,_,⟨_,rfl,_⟩,rfl,eq⟩|⟨_,⟨_,_,bad⟩,_⟩
      · exact ⟨c,found,rfl,eq⟩
      · contradiction
    · contradiction
  · rintro ⟨cell,live,rfl,rfl⟩
    exact .inl ⟨_,_,⟨_,live,rfl,rfl⟩,.inl ⟨_,(),⟨⟨_,live⟩,rfl,True.intro⟩,rfl,rfl⟩⟩

def localStore (sys : TimeZone.System) (o : ObjectId) (wall : Number) : Effect Value :=
  followed (extract (TimeZone.utc? sys wall)) (store o)

theorem run_utc (sys : TimeZone.System) (t : Number) :
    run δ (LocalDateFn.convertUTC sys t) = extract (TimeZone.utc? sys t) := by
  unfold LocalDateFn.convertUTC
  cases TimeZone.utc? sys t with
  | none => exact run_extract _
  | some x =>
    rw [run_done]
    funext h g out
    simp [success,extract]

theorem run_local (sys : TimeZone.System) (obj : ObjectId) (wall : Number) :
    run δ (LocalDateFn.storeLocal sys obj wall) = localStore sys obj wall := by
  simp only [LocalDateFn.storeLocal,Bind.bind,run_bind,run_store,run_utc,localStore]

end Ecma262.Runtime.DateAudit
