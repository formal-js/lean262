module

public import Ecma262.Runtime.GeneratorDefinitionAudit.Closure
public import Ecma262.Runtime.EnvironmentRecords.Declarative

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar EnvironmentRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h final : Heap} {ctx : ExecutionContext} {out : Outcome Value} {outer : EnvId}

def inferredName (hint : Option FunctionName) := hint.getD (.inl (.str JSString.empty))

private def anonymous (t : OrdinaryFunctionSyntax) (hint : Option FunctionName) : Program Value := do
  let ctx ← currentContext
  let outer ← required ctx.lexical
  return .object (← make ctx.realm t outer ctx.privateEnv (inferredName hint))

private theorem anonymous_code (t : OrdinaryFunctionSyntax) (hint : Option FunctionName) :
    instantiateGeneratorFunctionExpression t none hint = anonymous t hint := by
  simp only [anonymous,instantiateGeneratorFunctionExpression,make,inferredName,Option.isSome_none,
    Bool.false_and,Bool.false_eq_true,ite_false,Bind.bind,Program.bind_assoc]
  rfl

theorem anonymous_iff (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some outer)
    (t : OrdinaryFunctionSyntax) (hint : Option FunctionName) :
    Runs (ecmaDispatch initial opts host policy) h
      (instantiateGeneratorFunctionExpression t none hint) final out ↔
      ∃ fn, Created h ctx t outer ctx.privateEnv (inferredName hint) final fn ∧
        out = .ok (.object fn) := by
  rw [anonymous_code]
  simp only [anonymous,Bind.bind,context_iff,top,Option.some.injEq,exists_eq_left',required_iff,
    lexical]
  constructor
  · intro ran
    obtain ⟨_,_,closure,ret⟩ := Conventions.steps_iff.mp ran
    obtain ⟨fn,ok,rfl⟩ := (make_iff top t outer ctx.privateEnv (inferredName hint)).mp closure
    cases ret
    exact ⟨fn,ok,rfl⟩
  · rintro ⟨fn,ok,rfl⟩
    exact Conventions.steps_iff.mpr ⟨_,_,(make_iff top _ _ _ _).mpr ⟨fn,ok,rfl⟩,.done⟩

def waiting (outer : EnvId) (id : JSString) : Declarative :=
  (Declarative.create (some outer)).put id (some ⟨.immutableBinding false,none⟩)

def ready (outer : EnvId) (id : JSString) (fn : ObjectId) : Declarative :=
  (waiting outer id).put id (some ⟨.immutableBinding false,some (.object fn)⟩)

def preallocated (h : Heap) (outer scope : EnvId) (id : JSString) : Heap :=
  store h scope (.declarative (waiting outer id))

private def named (t : OrdinaryFunctionSyntax) (id : JSString) : Program Value := do
  let ctx ← currentContext
  let outer ← required ctx.lexical
  let scope ← newEnv (.declarative (.create (some outer)))
  createBinding scope id (.immutableBinding false)
  let fn ← make ctx.realm t scope ctx.privateEnv (.inl (.str id))
  initializeBinding scope id (.object fn)
  return .object fn

private theorem named_code (t : OrdinaryFunctionSyntax) (id : JSString) :
    instantiateGeneratorFunctionExpression t (some id) none = named t id := by
  simp only [named,instantiateGeneratorFunctionExpression,make,Option.isSome_none,
    Bool.and_false,Bool.false_eq_true,ite_false,Bind.bind,Program.bind_assoc]
  rfl

private theorem reserve (scope outer : EnvId) (id : JSString) :
    Runs δ (store h scope (.declarative (.create (some outer))))
      (createBinding scope id (.immutableBinding false)) final result ↔
      final = preallocated h outer scope id ∧ result = .ok () := by
  erw [Container.create_iff (c := .plain) (d := .create (some outer)) at_store trivial rfl]
  rw [EnvironmentRecords.replace]
  rfl

private theorem initialized {id : JSString}
    (closure : Created (preallocated h outer scope id) ctx t scope ctx.privateEnv
      (.inl (.str id)) built fn) :
    Runs δ built (initializeBinding scope id (.object fn)) final result ↔
      final = store built scope (.declarative (ready outer id fn)) ∧ result = .ok () := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := closure
  have waitingName : (waiting outer id).bindings id = some ⟨.immutableBinding false,none⟩ := by
    simp [waiting,Declarative.put]
  exact Container.initialize_iff (c := .plain) at_store trivial waitingName

def Named (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (outer : EnvId) (id : JSString) (final : Heap) (fn : ObjectId) : Prop :=
  ∃ scope built, h.envs scope = none ∧
    Created (preallocated h outer scope id) ctx t scope ctx.privateEnv (.inl (.str id)) built fn ∧
    final = store built scope (.declarative (ready outer id fn))

theorem named_iff (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some outer)
    (t : OrdinaryFunctionSyntax) (id : JSString) :
    Runs (ecmaDispatch initial opts host policy) h
      (instantiateGeneratorFunctionExpression t (some id) none) final out ↔
      ∃ fn, Named h ctx t outer id final fn ∧ out = .ok (.object fn) := by
  rw [named_code]
  simp only [named,Bind.bind,context_iff,top,Option.some.injEq,exists_eq_left',required_iff,lexical]
  constructor
  · intro ran
    obtain ⟨_,_,fresh,next⟩ := Conventions.steps_iff.mp ran
    obtain ⟨scope,free,rfl,rfl⟩ := fresh_iff.mp fresh
    obtain ⟨_,_,create,next⟩ := Conventions.steps_iff.mp next
    obtain ⟨rfl,rfl⟩ := (reserve scope outer id).mp create
    obtain ⟨built,_,closure,next⟩ := Conventions.steps_iff.mp next
    obtain ⟨fn,ok,rfl⟩ := (make_iff (h := preallocated h outer scope id) top t scope
      ctx.privateEnv (.inl (.str id))).mp closure
    obtain ⟨_,_,init,ret⟩ := Conventions.steps_iff.mp next
    obtain ⟨rfl,rfl⟩ := (initialized ok).mp init
    cases ret
    exact ⟨fn,⟨scope,built,free,ok,rfl⟩,rfl⟩
  · rintro ⟨fn,⟨scope,built,free,ok,rfl⟩,rfl⟩
    refine Conventions.steps_iff.mpr ⟨_,_,fresh_iff.mpr ⟨scope,free,rfl,rfl⟩,?_⟩
    refine Conventions.steps_iff.mpr ⟨_,_,(reserve scope outer id).mpr ⟨rfl,rfl⟩,?_⟩
    refine Conventions.steps_iff.mpr ⟨_,_,(make_iff (h := preallocated h outer scope id)
      top t scope ctx.privateEnv (.inl (.str id))).mpr ⟨fn,ok,rfl⟩,?_⟩
    exact Conventions.steps_iff.mpr ⟨_,_,(initialized ok).mpr ⟨rfl,rfl⟩,.done⟩

/-- An explicit expression name does not mutate any enclosing
environment. A lookup from the captured scope finds the same closure,
with an immutable non-strict self binding. -/
theorem Named.recursive {id : JSString} (ok : Named h ctx t outer id final fn) :
    ∃ scope cell, h.envs scope = none ∧ (∀ i, i ≠ scope → final.envs i = h.envs i) ∧
      final.objects fn = some cell ∧ cell.flavor =
        .function (FunctionDefinitionAudit.slots h ctx t false scope ctx.privateEnv) ∧
      cell.base.own (key "name") = some ⟨.data (.string id) false,false,true⟩ ∧
      final.envs scope = some (.declarative (ready outer id fn)) ∧
      (ready outer id fn).outer = some outer ∧
      (ready outer id fn).bindings id = some ⟨.immutableBinding false,some (.object fn)⟩ ∧
      ∀ δ strict, Runs δ final (getBindingValue scope id strict) final (.ok (.object fn)) := by
  obtain ⟨scope,built,free,created,rfl⟩ := ok
  obtain ⟨_,s,cell,_,_,_,units,_,live,_,_,_,flavor,_,_,shown,_,_,envs⟩ := created.shape
  have eq : s = id := Subtype.ext units
  subst s
  have initialized : (ready outer id fn).bindings id =
      some ⟨.immutableBinding false,some (.object fn)⟩ := by simp [ready,Declarative.put]
  refine ⟨scope,cell,free,?_,live,flavor,shown,at_store,rfl,initialized,?_⟩
  · intro i different
    rw [elsewhere different,envs,preallocated,elsewhere different]
  · intro δ strict
    exact read_value_iff.mpr (.direct at_store rfl initialized)

end Ecma262.Runtime.GeneratorDefinitionAudit
