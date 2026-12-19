module

public import Ecma262.Runtime.FunctionDefinitionAudit.Properties
public import Ecma262.Runtime.EnvironmentRecords.Declarative

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ScriptSyntax
open EnvironmentRecords (store Container at_store)

variable {initial : Realm} {opts : Options} {host : Host} {policy : Option Sort.Policy}
  {h mid final : Heap} {ctx : ExecutionContext} {t : OrdinaryFunctionSyntax}
  {outer env : EnvId} {fn : ObjectId} {s : JSString} {out : Outcome Value}

def pending (outer : EnvId) (s : JSString) : Declarative :=
  (Declarative.create (some outer)).put s (some ⟨.immutableBinding false,none⟩)

def filled (outer : EnvId) (s : JSString) (fn : ObjectId) : Declarative :=
  (pending outer s).put s (some ⟨.immutableBinding false,some (.object fn)⟩)

def localScope (h : Heap) (outer env : EnvId) (s : JSString) : Heap :=
  store h env (.declarative (pending outer s))

def Recursive (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (outer : EnvId) (s : JSString) (fn : ObjectId) (final : Heap) : Prop :=
  ∃ env mid, h.envs env = none ∧
    Built (localScope h outer env s) ctx t (.inl (.str s)) env ctx.privateEnv fn mid ∧
    final = store mid env (.declarative (filled outer s fn))

private def bindName (outer : EnvId) (s : JSString) : Program EnvId := do
  let e ← newEnv (.declarative (.create (some outer)))
  createBinding e s (.immutableBinding false)
  return e

private theorem bind_iff (outer : EnvId) (s : JSString) :
    Runs δ h (bindName outer s) final answer ↔
      ∃ env, h.envs env = none ∧ final = localScope h outer env s ∧ answer = .ok env := by
  unfold bindName
  erw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,allocated,next⟩
    obtain ⟨env,free,rfl,rfl⟩ := EnvironmentRecords.fresh_iff.mp allocated
    obtain ⟨_,_,bound,ret⟩ := Conventions.steps_iff.mp next
    obtain ⟨rfl,rfl⟩ := (Container.create_iff (c := .plain) (d := .create (some outer))
      EnvironmentRecords.at_store trivial rfl).mp bound
    cases ret
    exact ⟨env,free,EnvironmentRecords.replace ..,rfl⟩
  · rintro ⟨env,free,rfl,rfl⟩
    refine ⟨_,_,EnvironmentRecords.fresh_iff.mpr ⟨env,free,rfl,rfl⟩,?_⟩
    refine Conventions.steps_iff.mpr ⟨_,_,(Container.create_iff (c := .plain)
      (d := .create (some outer)) EnvironmentRecords.at_store trivial rfl).mpr ⟨rfl,rfl⟩,?_⟩
    rw [EnvironmentRecords.replace]
    exact .done

private theorem fill_name
    (created : Built (localScope h outer env s) ctx t (.inl (.str s)) env ctx.privateEnv fn mid) :
    Runs δ mid (initializeBinding env s (.object fn)) final answer ↔
      final = store mid env (.declarative (filled outer s fn)) ∧ answer = .ok () := by
  have record : mid.envs env = some (.declarative (pending outer s)) := by
    rw [created.envs]
    exact at_store
  exact Container.initialize_iff (c := .plain) (d := pending outer s) (k := .immutableBinding false)
    record trivial (by simp [pending,Declarative.put])

private theorem named_steps (t : OrdinaryFunctionSyntax) (s : JSString) :
    instantiateOrdinaryFunctionExpression t (some s) =
    Program.bind currentContext fun ctx =>
      Program.bind (required ctx.lexical) fun outer =>
        Program.bind (bindName outer s) fun env =>
          Program.bind (instantiateOrdinaryFunctionDeclaration t (.inl (.str s)) env ctx.privateEnv)
            fun fn => Program.bind (initializeBinding env s (.object fn)) (fun _ => .done (.object fn)) := by
  simp only [bindName,Bind.bind,Program.bind_assoc]
  rfl

theorem named_iff (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some outer)
    (t : OrdinaryFunctionSyntax) (s : JSString) :
    Runs (ecmaDispatch initial opts host policy) h (instantiateOrdinaryFunctionExpression t (some s))
        final out ↔ ∃ fn, Recursive h ctx t outer s fn final ∧ out = .ok (.object fn) := by
  rw [named_steps,EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨_,eq,next⟩
    cases Option.some.inj (eq.symm.trans top)
    obtain ⟨_,eq,tail⟩ := EnvironmentRecords.required_iff.mp next
    cases Option.some.inj (eq.symm.trans scope)
    obtain ⟨_,_,bind,more⟩ := Conventions.steps_iff.mp tail
    obtain ⟨env,free,rfl,rfl⟩ := (bind_iff _ _).mp bind
    obtain ⟨mid,_,create,init⟩ := Conventions.steps_iff.mp more
    obtain ⟨fn,built,rfl⟩ := (declaration_iff (h := localScope _ _ env s) top _ _ _ _).mp create
    obtain ⟨_,_,set,ret⟩ := Conventions.steps_iff.mp init
    obtain ⟨rfl,rfl⟩ := (fill_name built).mp set
    cases ret
    exact ⟨fn,⟨env,mid,free,built,rfl⟩,rfl⟩
  · rintro ⟨fn,⟨env,mid,free,built,rfl⟩,rfl⟩
    refine ⟨ctx,top,EnvironmentRecords.required_iff.mpr ⟨_,scope,?_⟩⟩
    refine Conventions.steps_iff.mpr ⟨_,_,(bind_iff _ _).mpr ⟨_,free,rfl,rfl⟩,?_⟩
    refine Conventions.steps_iff.mpr ⟨_,_,(declaration_iff (h := localScope h outer env s) top _ _ _ _).mpr ⟨_,built,rfl⟩,?_⟩
    exact Conventions.steps_iff.mpr ⟨_,_,(fill_name built).mpr ⟨rfl,rfl⟩,.done⟩

theorem anonymous_iff (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some outer)
    (t : OrdinaryFunctionSyntax) (inferred : Option (Key ⊕ PrivateName)) :
    Runs (ecmaDispatch initial opts host policy) h (instantiateOrdinaryFunctionExpression t none inferred)
        final out ↔
      ∃ fn, Built h ctx t (inferred.getD (.inl (.str JSString.empty))) outer ctx.privateEnv fn final ∧
        out = .ok (.object fn) := by
  unfold instantiateOrdinaryFunctionExpression
  erw [EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨_,eq,next⟩
    cases Option.some.inj (eq.symm.trans top)
    obtain ⟨_,eq,tail⟩ := EnvironmentRecords.required_iff.mp next
    cases Option.some.inj (eq.symm.trans scope)
    obtain ⟨_,_,start,ret⟩ := Conventions.steps_iff.mp tail
    obtain ⟨fn,built,rfl⟩ := (declaration_iff top _ _ _ _).mp start
    cases ret
    exact ⟨fn,built,rfl⟩
  · rintro ⟨fn,built,rfl⟩
    exact ⟨ctx,top,EnvironmentRecords.required_iff.mpr ⟨_,scope,Conventions.steps_iff.mpr
      ⟨_,_,(declaration_iff top _ _ _ _).mpr ⟨_,built,rfl⟩,.done⟩⟩⟩

theorem Recursive.observe (built : Recursive h ctx t outer s fn final) :
    ∃ (env : EnvId) (c : Cell), h.envs env = none ∧
      final.envs env = some (.declarative (filled outer s fn)) ∧
      (filled outer s fn).outer = some outer ∧
      (filled outer s fn).bindings s = some ⟨.immutableBinding false,some (.object fn)⟩ ∧
      (∀ i, i ≠ env → final.envs i = h.envs i) ∧
      Properties h ctx t env ctx.privateEnv fn s final c := by
  obtain ⟨env,mid,free,created,rfl⟩ := built
  obtain ⟨c,facts⟩ := created.string
  refine ⟨env,c,free,at_store,rfl,by simp [filled,Declarative.put],?_,?_⟩
  · intro i ne
    rw [EnvironmentRecords.elsewhere ne,created.envs]
    exact EnvironmentRecords.elsewhere ne
  exact ⟨facts.found,facts.captured,facts.realm,facts.inherits,facts.callable,
    facts.constructorFlag,facts.length,facts.functionName,facts.ordinary,facts.async⟩

theorem expression_kind (t : OrdinaryFunctionSyntax) (id : Option JSString) :
    (functionExpression t id).functionDefinition = true ∧
    (functionExpression t id).isAnonymousFunctionDefinition = id.isNone ∧
    (functionExpression t id).hasName = id.isSome := by cases id <;> exact ⟨rfl,rfl,rfl⟩

theorem name_inference (t : OrdinaryFunctionSyntax) (r : Realm) :
    (functionExpression t none).named r =
      some (fun key => instantiateOrdinaryFunctionExpression t none (some key)) := rfl

end Ecma262.Runtime.FunctionDefinitionAudit
