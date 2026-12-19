module

public import Ecma262.Runtime.ArrayJoin.Effects
public import Ecma262.Runtime.ComparisonAudit.Prototype

@[expose] public section

/-!
The exact effects of Object.prototype methods other than toString
and the legacy methods. In particular, key conversion is allowed to
execute user code before the receiver is coerced.
-/
namespace Ecma262.Runtime.ObjectPrototype
open ReferenceRecords OperatorsAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {recv v : Value} {h m f : Heap}
    {o : ObjectId} {k : Key} {err : Abrupt} {out : Outcome Value} {test : Bool}

def answer (test : Bool) (desc : Option Property) :=
  if test then desc.any Property.enumerable else desc.isSome

/-- The flag selects propertyIsEnumerable when true and hasOwnProperty
when false. Neither algorithm queries any prototype after [[GetOwnProperty]]. -/
def probe (δ : Dispatch) (r : Realm) (recv v : Value) (test : Bool) : Effect Value :=
  followed (coercion δ (toPropertyKey r.options v)) fun key =>
  followed (objectFor r recv) fun obj =>
  followed (method δ obj (.own key)) fun desc => success (.boolean (answer test desc))

theorem run_hasOwn :
    run δ (ObjectProto.hasOwn r recv v) = probe δ r recv v false := by
  simp only [ObjectProto.hasOwn,propertyKey,hasOwnProperty,Bind.bind,pure,run_bind,
    run_coercion,run_object,run_invoke,run_done,followed_assoc,followed_success]
  rfl

theorem run_enumerable :
    run δ (ObjectProto.propertyIsEnumerable r recv v) = probe δ r recv v true := by
  simp only [ObjectProto.propertyIsEnumerable,propertyKey,Bind.bind,pure,run_bind,
    run_coercion,run_object,run_invoke,run_done]
  rfl

theorem probe_ok :
    probe δ r recv v test h f (.ok result) ↔
      ∃ mid key, coercion δ (toPropertyKey r.options v) h mid (.ok key) ∧
      ∃ boxed obj, objectFor r recv mid boxed (.ok obj) ∧
      ∃ desc, method δ obj (.own key) boxed f (.ok desc) ∧
        result = .boolean (answer test desc) := by
  simp only [probe,followed_ok,success,Except.ok.injEq]
  grind

theorem probe_error :
    probe δ r recv v test h f (.error err) ↔
      coercion δ (toPropertyKey r.options v) h f (.error err) ∨
      ∃ mid key, coercion δ (toPropertyKey r.options v) h mid (.ok key) ∧
        (objectFor r recv mid f (.error err) ∨
        ∃ boxed obj, objectFor r recv mid boxed (.ok obj) ∧
          method δ obj (.own key) boxed f (.error err)) := by
  simp [probe,followed_error,success]

/-- Even a nullish receiver can leave the heap modified by a successful
or throwing conversion of the key. -/
theorem nullish (bad : recv = .null ∨ recv = .undefined) :
    probe δ r recv v test h f out ↔
      (∃ key, coercion δ (toPropertyKey r.options v) h f (.ok key) ∧
        out = .error (.fault .typeError)) ∨
      ∃ err, coercion δ (toPropertyKey r.options v) h f (.error err) ∧ out = .error err := by
  rcases bad with rfl|rfl <;> simp only [probe,objectFor,followed_failure] <;>
    simp only [followed,ReferenceRecords.failure] <;> grind

theorem own_key :
    probe δ r (.object o) (keyValue k) test h f out ↔
      (∃ desc, method δ o (.own k) h f (.ok desc) ∧
        out = .ok (.boolean (answer test desc))) ∨
      ∃ err, method δ o (.own k) h f (.error err) ∧ out = .error err := by
  have fixed : coercion δ (toPropertyKey r.options (keyValue k)) = success k := by
    cases k <;> rfl
  simp only [probe,fixed,objectFor,followed_success]
  simp only [followed,success]
  grind

/-- The search starts by *reading* the candidate object's prototype.
The candidate itself is never tested as the initial result. -/
def prototype (δ : Dispatch) (r : Realm) (recv : Value) : Value → Effect Value
  | .object obj => followed (objectFor r recv) fun target =>
      followed (ComparisonAudit.Chain δ target obj) fun b => success (.boolean b)
  | _ => success (.boolean false)

theorem run_prototype :
    run δ (ObjectProto.isPrototypeOf r recv v) = prototype δ r recv v := by
  cases v <;> first | exact run_done _ | skip
  simp only [ObjectProto.isPrototypeOf,Bind.bind,pure,run_bind,run_object,
    ComparisonAudit.run_chain,run_done,prototype]

theorem non_object (primitive : v.kind ≠ .object) :
    Runs δ h (ObjectProto.isPrototypeOf r recv v) f out ↔
      f = h ∧ out = .ok (.boolean false) := by
  change run δ _ _ _ _ ↔ _
  rw [run_prototype]
  cases v <;> first | rfl | exact False.elim (primitive rfl)

theorem prototype_error :
    prototype δ r recv (.object o) h f (.error err) ↔
      objectFor r recv h f (.error err) ∨ ∃ mid target,
        objectFor r recv h mid (.ok target) ∧
          ComparisonAudit.Chain δ target o mid f (.error err) := by
  simp [prototype,followed_error,success]

theorem prototype_ok :
    prototype δ r recv (.object o) h f (.ok result) ↔
      ∃ mid target, objectFor r recv h mid (.ok target) ∧
      ∃ b, ComparisonAudit.Chain δ target o mid f (.ok b) ∧ result = .boolean b := by
  simp only [prototype,followed_ok,success,Except.ok.injEq]
  grind

/-- GetV boxes for the property lookup, retaining the original value
for both the getter and the subsequent call. No reserved argument is
passed and no conversion of the return value takes place. -/
def locale (δ : Dispatch) (r : Realm) (recv : Value) :=
  ArrayJoin.invoked δ r recv toStringKey []

theorem run_locale : run δ (ObjectProto.localeString r recv) = locale δ r recv :=
  ArrayJoin.run_invoked _

theorem locale_iff :
    locale δ r recv h f out ↔
      (∃ boxed obj, objectFor r recv h boxed (.ok obj) ∧
        ((∃ mid fn, method δ obj (.get toStringKey recv) boxed mid (.ok fn) ∧
          dispatchCall δ fn recv [] mid f out) ∨
          ∃ err, method δ obj (.get toStringKey recv) boxed f (.error err) ∧ out = .error err)) ∨
      ∃ err, objectFor r recv h f (.error err) ∧ out = .error err := Iff.rfl

def identity (r : Realm) (recv : Value) :=
  followed (objectFor r recv) fun obj => success (Value.object obj)

theorem run_value : run δ (ObjectProto.valueOf r recv) = identity r recv := by
  simp only [ObjectProto.valueOf,identity,Bind.bind,pure,run_bind,run_object,run_done]

theorem value_object :
    Runs δ h (ObjectProto.valueOf r (.object o)) f out ↔
      f = h ∧ out = .ok (.object o) := EnvironmentRecords.finish_iff

theorem value_ok :
    identity r recv h f (.ok result) ↔
      ∃ obj, objectFor r recv h f (.ok obj) ∧ result = .object obj := by
  simp only [identity,followed_ok,success,Except.ok.injEq]
  grind

end Ecma262.Runtime.ObjectPrototype
