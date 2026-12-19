module

public import Ecma262.Runtime.ObjectGrouping.Arrays
public import Ecma262.Runtime.ObjectGrouping.Entries
public import Ecma262.Runtime.ObjectPublic

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open DestructuringAudit.Fresh (data)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r initial : Realm} {h final : Heap} {c : Cell}
    {items cb : Value} {o : ObjectId} {gs : Groups Key}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Both newly created target objects are extensible ordinary objects
with only configurable writable enumerable data properties. -/
structure Plain (proto : Option ObjectId) (c : Cell) : Prop where
  flavor : c.flavor = .ordinary
  notTyped : c.typedArray = none
  parent : c.base.prototype = proto
  ext : c.base.extensible = true
  fields : ∀ k p, c.base.own k = some p → ∃ v, p = data v

def put (c : Cell) (k : Key) (v : Value) := {c with base := c.base.put k (data v)}

theorem Plain.empty (proto : Option ObjectId) : Plain proto (ordinaryWithSlots proto []) :=
  ⟨rfl,rfl,rfl,rfl,fun _ _ eq => by cases eq⟩

theorem Plain.put_data (state : Plain proto c) (k : Key) (v : Value) : Plain proto (put c k v) := by
  refine ⟨state.flavor,state.notTyped,state.parent,state.ext,?_⟩
  intro j p own
  by_cases same : j = k
  · subst j; exact ⟨v,by simpa [put,Ordinary.put] using own.symm⟩
  · exact state.fields j p (by simpa [put,Ordinary.put,same] using own)

theorem Plain.define (state : Plain proto c) (live : h.objects o = some c)
    (k : Key) (v : Value) :
    Exact dispatch h (createDataPropertyOrThrow o k v) (h.set o (put c k v)) () := by
  have valid : Descriptor.validate c.base.extensible (dataDescriptor v) (c.base.own k)
      = some (data v) := by
    cases ex : c.base.own k with
    | none => rw [state.ext]; rfl
    | some p => obtain ⟨_,rfl⟩ := state.fields k p ex; rfl
  apply Exact.define
  intro last out
  have selected : (dispatch).body h.contexts o c (.defineOwn k (dataDescriptor v)) =
      some (saveChange o c (c.base.defineOwnProperty k (dataDescriptor v))) := by
    simp [ecmaDispatch,runtimeDispatch,state.flavor,state.notTyped,objectDispatch,ordinaryBody]
  rw [StringInstances.invoke_iff live selected,ArrayInstances.save_iff live,
    Ordinary.defineOwnProperty,valid]
  rfl

def emit (r : Realm) (o : ObjectId) (gs : Groups Key) : Program Value := do
  for (k,vs) in gs do
    createDataPropertyOrThrow o k (.object (← createArrayFromList r vs))
  return .object o

theorem emit_cons (r : Realm) (o : ObjectId) (k : Key) (vs : List Value) (gs : Groups Key) :
    emit r o ((k,vs)::gs) = Program.bind (createArrayFromList r vs) fun arr =>
      Program.bind (createDataPropertyOrThrow o k (.object arr)) fun _ => emit r o gs := by
  simp only [emit,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

def definitions (δ : Dispatch) (r : Realm) (o : ObjectId) : Groups Key → Effect Value
  | [] => success (.object o)
  | (k,vs)::rest =>
    followed (run δ (createArrayFromList r vs)) fun arr =>
    followed (ArrayFrom.define δ o k (.object arr)) fun _ => definitions δ r o rest

theorem run_emit : run δ (emit r o gs) = definitions δ r o gs := by
  induction gs with
  | nil => exact run_done _
  | cons pair rest ih =>
    obtain ⟨k,vs⟩ := pair
    rw [emit_cons,definitions,run_bind]
    simp only [run_bind,ArrayFrom.run_define,ih]

def steps (δ : Dispatch) (r : Realm) (items cb : Value) : Effect Value :=
  followed (groups δ r items cb) fun gs =>
  followed (allocate (ordinaryWithSlots none [])) fun obj =>
    definitions δ r obj gs

theorem run_objectGroupBy : run δ (objectGroupBy r items cb) = steps δ r items cb := by
  change run δ (Program.bind (groupBy r items cb (propertyKey r)) fun gs =>
    Program.bind (ordinaryObjectCreate none) fun o => emit r o gs) = _
  simp only [steps,run_bind,run_groups,ordinaryObjectCreate,ordinaryObjectCreateWithSlots,
    run_alloc,run_emit]

theorem public_group (ins : ObjectPublic.Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, ObjectPublic.Link r h (.ctor .groupBy) fn ∧ ∀ f out,
      Runs dispatch h (ObjectPublic.publicCall r (.ctor .groupBy) recv args) f out ↔
      ArrayPublic.observe r fn (steps dispatch r (argument args 0) (argument args 1)) h f out :=
  ObjectPublic.installed ins (.ctor .groupBy) rfl run_objectGroupBy

theorem public_entries (ins : ObjectPublic.Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, ObjectPublic.Link r h (.ctor .fromEntries) fn ∧ ∀ f out,
      Runs dispatch h (ObjectPublic.publicCall r (.ctor .fromEntries) recv args) f out ↔
      ArrayPublic.observe r fn (Entries.steps dispatch r (argument args 0)) h f out :=
  ObjectPublic.installed ins (.ctor .fromEntries) rfl Entries.run_fromEntries

end Ecma262.Runtime.ObjectGrouping
