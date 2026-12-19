module

public import Ecma262.Runtime.WeakConstructors
public import Ecma262.Runtime.WeakModel.Mask
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.Runtime.CollectionAbruptBase

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
Read consistency at the actual WeakRef.prototype.deref call boundary.
Masks affect the read after the brand check. This covers calls borrowed
from another realm as well as the ordinary unmasked operation.
-/
namespace Ecma262.Runtime.WeakContinuity
open WeakConstructors WeakModel WeakProcessing

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {fn o : ObjectId} {h f : Heap} {c : Cell}
    {recv v : Value} {args : List Value} {xs : Targets} {out : Outcome Value}

/-- Only the function, not its mutable public properties, identifies
a borrowed built-in. -/
def Method (r : Realm) (h : Heap) (fn : ObjectId) : Prop :=
  ∃ c, h.objects fn = some c ∧ c.realm = some r ∧
    c.flavor = .builtin (.weak .deref) ∧ c.callable = true

theorem installed (record : Record r h .ref flag) :
    ∃ fn, StandardObjects.own h (r.weakProto .ref) (key "deref") =
      some (StandardObjects.Attributes.data {} (.object fn)) ∧ Method r h fn := by
  have atProto : MethodAt r h .ref (lit "deref") 0 .deref :=
    record.methods (lit "deref",0,.deref) (.head _)
  obtain ⟨method,link,entry⟩ := atProto.linked
  obtain ⟨c,live,owner,kind,can,_⟩ := entry.live
  exact ⟨method,link,c,live,owner,kind,can⟩

/-- The same query as in the certified residual language. At the
public boundary internal faults have to be published in the built-in's
realm. A dangling receiver identity has no execution. -/
def Seen (r : Realm) (h : Heap) (xs : Targets) (recv : Value)
    (f : Heap) (out : Outcome Value) : Prop :=
  match out with
  | .ok value => Query.dereference h xs recv = some (f,.ok value)
  | .error e =>
    Query.dereference h xs recv = some (h,.error (.fault .typeError)) ∧
      ∃ id, h.objects id = none ∧
        f = h.set id (errorCell (r.errorProto (.native .typeError))) ∧ e = .thrown (.object id)

private theorem changed (stack : ContextStack) :
    Query.dereference {h with contexts := stack} xs recv =
      (Query.dereference h xs recv).map fun q => ({q.1 with contexts := stack},q.2) := by
  cases recv <;> try rfl
  rename_i obj
  simp only [Query.dereference]
  cases found : h.objects obj with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    rcases c.weakRefTarget with _|_|v
    · rfl
    · rfl
    · simp only [Query.refResult]; split <;> rfl

private theorem error {m : Heap} {e : Abrupt}
    (fault : Query.dereference h xs recv = some (m,.error e)) :
    m = h ∧ e = .fault .typeError := by
  cases recv <;> try (cases fault; exact ⟨rfl,rfl⟩)
  rename_i obj
  simp only [Query.dereference] at fault
  cases found : h.objects obj with
  | none => rw [found] at fault; contradiction
  | some c =>
    simp only [found,Option.map_some] at fault
    rcases slot : c.weakRefTarget with _|_|v <;> rw [slot,Query.refResult] at fault
    · cases fault; exact ⟨rfl,rfl⟩
    · cases fault
    · split at fault <;> cases fault

private theorem exposure :
    Runs (obliviousDispatch δ xs) h (wrap r fn (weakRefPrototypeDeref recv)) f out ↔ Seen r h xs recv f out := by
  rw [wrap,GlobalAudit.restored]
  cases out with
  | ok v =>
    simp only [Seen,BufferConstructors.exposed_ok,WeakModel.direct,changed]
    cases found : Query.dereference h xs recv with
    | none => simp
    | some q =>
      have stable : q.1.contexts = h.contexts := by
        have eq := changed (recv := recv) (h := h) (xs := xs) h.contexts
        change Query.dereference h xs recv = _ at eq
        rw [found] at eq
        exact congrArg (fun pair => pair.1.contexts) (Option.some.inj eq)
      rcases q with ⟨m,a⟩
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
      change m.contexts = h.contexts at stable
      constructor
      · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩
        exact ⟨by rw [←stable],rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,⟨rfl,rfl⟩,by rw [←stable]⟩
  | error e =>
    simp only [Seen,CollectionAbrupt.expose_error,WeakModel.direct]
    constructor
    · rintro ⟨_,⟨_,_,fault,pub⟩,rfl⟩
      obtain ⟨rfl,rfl⟩ := error fault
      obtain ⟨id,free,rfl,rfl⟩ := pub
      refine ⟨?_,id,free,rfl,rfl⟩
      rw [changed] at fault
      obtain ⟨⟨m,a⟩,q,eq⟩ := Option.map_eq_some_iff.mp fault
      obtain ⟨_,rfl⟩ := Prod.mk.inj eq
      obtain ⟨rfl,_⟩ := error q
      exact q
    · rintro ⟨fault,id,free,rfl,rfl⟩
      refine ⟨_,⟨{h with contexts := active r fn :: h.contexts},.fault .typeError,?_,
        id,free,rfl,rfl⟩,rfl⟩
      rw [changed,fault]; rfl

theorem oblivious (entry : Method r h fn) :
    Runs (obliviousDispatch (ecmaDispatch initial opts host policy) xs) h
      (call (.object fn) recv args) f out ↔ Seen r h xs recv f out := by
  obtain ⟨c,live,realm,tag,callable⟩ := entry
  let δ := ecmaDispatch initial opts host policy
  have body : (obliviousDispatch δ xs).body h.contexts fn c (.call recv args) =
      some (wrap r fn (weakRefPrototypeDeref recv)) := by
    simp only [obliviousDispatch,δ,ecmaDispatch,runtimeDispatch,tag,builtinBody,
      realm,Option.map_some,wrap,active]
    rfl
  rw [← exposure (δ := δ) (fn := fn),← StringInstances.invoke_iff live body]
  change Runs _ _ (Program.bind (read fn) (fun c =>
    if c.callable then invoke fn (.call recv args) else .raise .typeError)) _ _ ↔ _
  rw [CollectionKeys.Methods.read_at live,callable,ite_eq_left rfl]

theorem ordinary (entry : Method r h fn) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args) f out ↔
      Seen r h [] recv f out := by
  rw [← empty_dispatch (ecmaDispatch initial opts host policy) standard_compatible]
  exact oblivious entry

def Slot (h : Heap) (o : ObjectId) (value : Option Value) :=
  ∃ c, h.objects o = some c ∧ c.weakRefTarget = some value

theorem hit (slot : Slot h o (some v)) :
    Seen r h xs (.object o) f out ↔
      if v ∈ xs then f = h ∧ out = .ok .undefined
      else f = keep h v ∧ out = .ok v := by
  obtain ⟨c,found,target⟩ := slot
  cases out <;> by_cases mem : v ∈ xs <;>
    simp [Seen,Query.dereference,found,target,Query.refResult,mem,keep,eq_comm]

theorem empty (slot : Slot h o none) :
    Seen r h xs (.object o) f out ↔ f = h ∧ out = .ok .undefined := by
  obtain ⟨c,found,target⟩ := slot
  cases out <;> simp [Seen,Query.dereference,found,target,Query.refResult,eq_comm]

theorem unbranded (found : h.objects o = some c) (missing : c.weakRefTarget = none) :
    Seen r h xs (.object o) f out ↔
      ∃ id, h.objects id = none ∧
        f = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object id)) := by
  cases out <;> simp [Seen,Query.dereference,found,missing,Query.refResult,Query.invalid]

theorem reader (ok : Compatible δ []) (seen : Seen r h [] (.object o) f (.ok v)) (defined : v ≠ .undefined) :
    v ∈ f.keptAlive ∧ Slot f o (some v) := by
  have actual : Runs δ h (weakRefPrototypeDeref (.object o)) f (.ok v) := by
    rw [←Query.ordinary_deref,Query.deref_iff ok]
    exact seen
  exact dereferenced actual defined

/-- Inverting even an abrupt public call, no existing cell changes.
A failed brand check can allocate only a fresh error. -/
theorem Seen.existing (seen : Seen r h xs recv f out) (found : h.objects o = some c) :
    f.objects o = some c := by
  cases out with
  | error e =>
    obtain ⟨_,id,free,rfl,_⟩ := seen
    exact (Heap.get_other _ _ _ _ (by rintro rfl; rw [free] at found; contradiction)).trans found
  | ok v =>
    change Query.dereference h xs recv = some (f,.ok v) at seen
    cases recv <;> try cases seen
    rename_i id
    simp only [Query.dereference] at seen
    obtain ⟨obj,_,eq⟩ := Option.map_eq_some_iff.mp seen
    rcases slot : obj.weakRefTarget with _|_|value <;> rw [slot,Query.refResult] at eq
    · cases eq
    · cases eq; exact found
    · split at eq <;> cases eq <;> exact found

end Ecma262.Runtime.WeakContinuity
