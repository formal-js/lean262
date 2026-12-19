module

public import Ecma262.Runtime.Conventions
public import Ecma262.Runtime.HostLayer.Exotic.Routing
public import Ecma262.Runtime.StandardObjects
public import Ecma262.Runtime.GlobalAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Builtins
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The receiver is uninitialized on construction. The target is the
actual NewTarget supplied to [[Construct]], including a derived class. -/
inductive Entry where
  | call (receiver : Value)
  | construct (newTarget : ObjectId)

def Entry.thisValue : Entry → Option Value
  | .call value => some value
  | .construct _ => none

def Entry.newTarget : Entry → Value
  | .call _ => .undefined
  | .construct t => .object t

/-- The default built-in function conventions of clause 17. An extension
can observe missing arguments without losing their undefined values. -/
structure Definition where
  realm : Realm
  name : JSString
  length : Nat
  finite : (Number.ofInt length).isIntegral = true
  constructor : Bool
  asynchronous : Bool
  algorithm : ObjectId → Entry → List Value → Program Value

def Definition.cell (d : Definition) : Cell :=
  let base := (Ordinary.create (some d.realm.functionProto)).put lengthKey
    (metadata (.number (.ofInt d.length)))
  {base := base.put (key "name") (metadata (.string d.name)),
   initialName := some d.name,flavor := .hostExotic,callable := true,
   constructor := d.constructor,realm := some d.realm}

def Definition.body (d : Definition) (o : ObjectId) (entry : Entry) (args : List Value) :
    Program Value :=
  let action := d.algorithm o entry args
  if d.asynchronous then asyncBuiltin d.realm action else action

def frame (r : Realm) (o : ObjectId) : ExecutionContext :=
  {realm := r,function := some o}

/-- An invalid implementation result violates the constructor assertion.
The specification does not manufacture a TypeError for this case. -/
def resultObject : Value → Program ObjectId
  | .object o => pure o
  | _ => required none

def Definition.method (d : Definition) (o : ObjectId) (c : Cell) :
    Method α → Option (Program α)
  | .call recv args =>
    some (withContext (frame d.realm o) (exposeThrow d.realm (d.body o (.call recv) args)))
  | .construct args target =>
    if d.constructor then
      some (do
        let value ← withContext (frame d.realm o)
          (exposeThrow d.realm (d.body o (.construct target) args))
        resultObject value)
    else none
  | m => ordinaryBody o c m

abbrev Registry := ObjectId → Option Definition

def install (base : Host) (registry : Registry) : Host :=
  {base with
   ordinaryGetPrototypeOf := fun o => (registry o).isSome || base.ordinaryGetPrototypeOf o
   methods := fun {_} stack o c m =>
     match registry o with
     | none => base.methods stack o c m
     | some d => d.method o c m}

variable {δ : Dispatch} {base : Host} {registry : Registry} {d : Definition}
    {o : ObjectId} {h f : Heap} {c : Cell} {out : Outcome α}

theorem created (d : Definition) :
    Conformance.creationAllowed .builtin d.cell ∧
    d.cell.realm = some d.realm ∧ d.cell.initialName = some d.name ∧
    d.cell.base.prototype = some d.realm.functionProto ∧ d.cell.base.extensible = true ∧
    d.cell.callable = true ∧ d.cell.constructor = d.constructor ∧
    d.cell.base.order = [lengthKey,key "name"] ∧
    d.cell.base.own lengthKey = some (metadata (.number (.ofInt d.length))) ∧
    d.cell.base.own (key "name") = some (metadata (.string d.name)) ∧
    d.cell.base.own (key "prototype") = none :=
  ⟨⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unchanged (outside : registry o = none) (stack : ContextStack) (m : Method α) :
    (install base registry).exoticBody stack o c m = base.exoticBody stack o c m := by
  cases m <;> simp [Host.exoticBody,install,outside]

structure Live (δ : Dispatch) (h : Heap) (o : ObjectId) (d : Definition) : Prop where
  routed : Exotic.Routed δ
  implementation : ∃ base registry, δ.host = install base registry ∧ registry o = some d
  resident : ∃ c, h.objects o = some c ∧ c.flavor = .hostExotic ∧ c.realm = some d.realm ∧
    c.callable = true ∧ c.constructor = d.constructor

theorem Live.call (live : Live δ h o d) (recv : Value) (args : List Value) :
    Runs δ h (invoke o (.call recv args)) f result ↔
      (∃ mid, Runs δ {h with contexts := frame d.realm o :: h.contexts}
        (exposeThrow d.realm (d.body o (.call recv) args)) mid result ∧
        f = {mid with contexts := h.contexts}) ∧ Host.normalOrThrow result = true := by
  obtain ⟨c,found,kind,_,callable,_⟩ := live.resident
  obtain ⟨base,registry,eq,hit⟩ := live.implementation
  rw [Exotic.Routed.delegated (m := .call recv args) live.routed found kind (fun _ => callable) callable rfl]
  simp only [eq,install,hit,Definition.method,Option.some.injEq,exists_eq_left',
    GlobalAudit.restored]

theorem Live.construct (live : Live δ h o d) (yes : d.constructor = true)
    (args : List Value) (target : ObjectId) :
    Runs δ h (invoke o (.construct args target)) f result ↔
      Runs δ h (do
        let v ← withContext (frame d.realm o)
          (exposeThrow d.realm (d.body o (.construct target) args))
        resultObject v) f result ∧ Host.normalOrThrow result = true := by
  obtain ⟨c,found,kind,_,callable,ctor⟩ := live.resident
  obtain ⟨base,registry,eq,hit⟩ := live.implementation
  rw [Exotic.Routed.delegated (m := .construct args target) live.routed found kind (fun _ => callable) (ctor.trans yes) rfl]
  simp only [eq,install,hit,Definition.method,yes,ite_true,Option.some.injEq,exists_eq_left']

theorem Live.method_only (live : Live δ h o d) (no : d.constructor = false)
    (args : List Value) (target : ObjectId) :
    ¬ Runs δ h (invoke o (.construct args target)) f result := by
  obtain ⟨c,found,kind,_,_,ctor⟩ := live.resident
  rw [Exotic.Routed.execution live.routed found kind]
  simp [Host.exoticBody,ctor,no]

theorem asserted {v : Value} :
    Runs δ h (resultObject v) f result ↔
      ∃ id, v = .object id ∧ h = f ∧ result = .ok id := by
  constructor
  · intro proof
    cases v <;> cases proof
    all_goals first
      | exact ⟨_,rfl,rfl,rfl⟩
      | rename_i _ _ exec _; obtain ⟨_,bad,_⟩ := EnvironmentRecords.evidence exec; cases bad
  · rintro ⟨_,rfl,rfl,rfl⟩
    exact .done

/-- Every completion restores the caller. A successful constructor
returns exactly the object produced by its algorithm. -/
theorem Live.constructor_result (live : Live δ h o d) (yes : d.constructor = true)
    (args : List Value) (target : ObjectId) :
    Runs δ h (invoke o (.construct args target)) f result ↔
      (∃ mid, Runs δ {h with contexts := frame d.realm o :: h.contexts}
        (exposeThrow d.realm (d.body o (.construct target) args)) mid
        (result.map Value.object) ∧ f = {mid with contexts := h.contexts}) ∧
        Host.normalOrThrow result = true := by
  rw [live.construct yes]
  apply and_congr_left'
  simp only [Bind.bind,Conventions.question_iff,asserted,GlobalAudit.restored]
  constructor
  · rintro (⟨_,_,⟨mid,run,eq⟩,id,rfl,rfl,rfl⟩|⟨err,⟨mid,run,eq⟩,rfl⟩)
    · exact ⟨mid,run,eq⟩
    · exact ⟨mid,run,eq⟩
  · rintro ⟨mid,run,eq⟩
    cases result with
    | ok id => exact .inl ⟨_,_,⟨mid,run,eq⟩,id,rfl,rfl,rfl⟩
    | error err => exact .inr ⟨err,⟨mid,run,eq⟩,rfl⟩

/-- Registering the implementation alone is insufficient. The fresh
allocation must install the matching creation-time cell. -/
theorem allocate (route : Exotic.Routed δ)
    (implementation : δ.host = install base registry) (hit : registry o = some d)
    (fresh : h.objects o = none) :
    Runs δ h (alloc d.cell) (h.set o d.cell) (.ok o) ∧
    Live δ (h.set o d.cell) o d ∧ Conformance.creationAllowed .builtin d.cell := by
  exact ⟨.step (.alloc fresh) .done,
    ⟨route,⟨base,registry,implementation,hit⟩,d.cell,Heap.get_set ..,rfl,rfl,rfl,rfl⟩,
    (created d).1⟩

/-- Even if the property appears only through the internal method,
forbidden-extension checks protect the result and any extracted getter.
An object freshly supplied by the host cannot inherit a standard
exception from an absent object in the unextended heap. -/
theorem caller_restricted {t : Conformance.Objects δ}
    (rules : Conformance.ForbiddenExtensions profile ext δ t standard reference api locale)
    (extra : standard.objects o = none) (live : Live δ (t.heaps n) o d)
    (observed : Executes δ (t.heaps n) (.invoke o (.own (key "caller"))) f (.ok (some prop))) :
    Conformance.CallerExtension δ t.heaps n o ∧
    Conformance.safeCallerProperty δ t.heaps n f prop := by
  obtain ⟨c,existsCell,_,_,callable,_⟩ := live.resident
  have guard := rules.property n o c existsCell callable (.inr ⟨f,prop,observed⟩)
    (fun _ old => by cases extra.symm.trans old)
  exact ⟨guard,guard.own f prop observed⟩

end Ecma262.Runtime.HostLayer.Builtins
