module

public import Ecma262.Runtime.FunctionDefinitionAudit.Constructor
public import Ecma262.Runtime.ArrowAudit.Name

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar
open ArrowAudit (named nameUnits set_name_iff)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h final : Heap} {ctx : ExecutionContext} {out : Outcome ObjectId} {fn : ObjectId}

def proto (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax) : ObjectId :=
  if t.asynchronous then ctx.realm.asyncFunctionProto else ctx.realm.functionProto

def closure (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (env : EnvId) (priv : Option PrivateEnv) (s : JSString) : Cell :=
  named (functionCell h ctx t (proto ctx t) false env priv) s

def installed (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (env : EnvId) (priv : Option PrivateEnv) (fn : ObjectId) (s : JSString) : Heap :=
  (created h ctx t (proto ctx t) false env priv fn).set fn (closure h ctx t env priv s)

def Finish (r : Realm) (async : Bool) (cell : Cell) (fn : ObjectId) (mid final : Heap) : Prop :=
  if async then final = mid else
    ∃ p, mid.objects p = none ∧ fn ≠ p ∧ final = constructed mid r fn cell p

/-- The only choices are the fresh function and (for ordinary functions)
prototype identities. Symbol names require an actual bounded String of the
specified code units, including the brackets. -/
def Built (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (name : Key ⊕ PrivateName) (env : EnvId) (priv : Option PrivateEnv)
    (fn : ObjectId) (final : Heap) : Prop :=
  h.objects fn = none ∧ ∃ s : JSString, s.val = nameUnits h name ∧
    Finish ctx.realm t.asynchronous (closure h ctx t env priv s) fn
      (installed h ctx t env priv fn s) final

private def complete (r : Realm) (async : Bool) (fn : ObjectId) : Program ObjectId := do
  unless async do makeConstructor r fn
  return fn

private theorem complete_iff {cell : Cell} {context : FunctionSlots}
    (live : h.objects fn = some cell) (kind : cell.flavor = .function context)
    (ext : cell.base.extensible = true) (unused : cell.base.own (key "prototype") = none)
    (r : Realm) (async : Bool) :
    Runs (ecmaDispatch initial opts host policy) h (complete r async fn) final out ↔
      Finish r async cell fn h final ∧ out = .ok fn := by
  cases async
  · change Runs _ _ (Program.bind (makeConstructor r fn) (fun _ => .done fn)) _ _ ↔ _
    rw [Conventions.steps_iff]
    constructor
    · rintro ⟨_,_,created,done⟩
      obtain ⟨p,free,ne,rfl,rfl⟩ := (constructor_iff live kind ext unused r).mp created
      cases done
      exact ⟨⟨p,free,ne,rfl⟩,rfl⟩
    · rintro ⟨⟨p,free,ne,rfl⟩,rfl⟩
      exact ⟨_,_,(constructor_iff live kind ext unused r).mpr ⟨p,free,ne,rfl,rfl⟩,.done⟩
  · exact ArrayInstances.done_iff

private theorem naming {t : OrdinaryFunctionSyntax} {env : EnvId} {priv : Option PrivateEnv}
    {name : Key ⊕ PrivateName} {answer : Outcome Unit} :
    Runs (ecmaDispatch initial opts host policy)
      (created h ctx t (proto ctx t) false env priv fn) (setFunctionName fn name) final answer ↔
      ∃ s : JSString, s.val = nameUnits h name ∧
        final = installed h ctx t env priv fn s ∧ answer = .ok () := by
  rw [set_name_iff (created_get ..) rfl rfl rfl]
  cases name with
  | inl key => cases key <;> rfl
  | inr => rfl

private theorem finish_installed {t : OrdinaryFunctionSyntax} {env : EnvId} {priv : Option PrivateEnv}
    {s : JSString} :
    Runs (ecmaDispatch initial opts host policy) (installed h ctx t env priv fn s)
      (complete ctx.realm t.asynchronous fn) final out ↔
      Finish ctx.realm t.asynchronous (closure h ctx t env priv s) fn
        (installed h ctx t env priv fn s) final ∧ out = .ok fn :=
  complete_iff (cell := closure h ctx t env priv s) (Heap.get_set ..) rfl rfl rfl _ _

theorem declaration_iff (top : h.contexts.head? = some ctx) (t : OrdinaryFunctionSyntax)
    (name : Key ⊕ PrivateName) (env : EnvId) (priv : Option PrivateEnv) :
    Runs (ecmaDispatch initial opts host policy) h
      (instantiateOrdinaryFunctionDeclaration t name env priv) final out ↔
      ∃ fn, Built h ctx t name env priv fn final ∧ out = .ok fn := by
  unfold instantiateOrdinaryFunctionDeclaration
  erw [EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨_,eq,next⟩
    cases Option.some.inj (eq.symm.trans top)
    obtain ⟨_,_,start,tail⟩ := Conventions.steps_iff.mp next
    obtain ⟨fn,free,rfl,rfl⟩ := (create_iff top t (proto _ t) false env priv).mp start
    obtain ⟨_,_,set,rest⟩ := Conventions.steps_iff.mp tail
    obtain ⟨s,units,rfl,rfl⟩ := naming.mp set
    obtain ⟨done,ret⟩ := finish_installed.mp rest
    exact ⟨fn,⟨free,s,units,done⟩,ret⟩
  · rintro ⟨fn,⟨free,s,units,done⟩,rfl⟩
    refine ⟨ctx,top,Conventions.steps_iff.mpr ⟨_,_,(create_iff top t (proto ctx t) false env priv).mpr
      ⟨fn,free,rfl,rfl⟩,?_⟩⟩
    exact Conventions.steps_iff.mpr ⟨_,_,naming.mpr ⟨s,units,rfl,rfl⟩,
      finish_installed.mpr ⟨done,rfl⟩⟩

end Ecma262.Runtime.FunctionDefinitionAudit
