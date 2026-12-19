module

public import Ecma262.Runtime.DeclarationAudit.Resource

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {kind : Option DisposeKind} {strict : Bool} {item : BindingItem}
  {h final : Heap} {n : JSString} {env : EnvId} {v : Value}

def resolve (δ : Dispatch) (n : JSString) (strict : Bool) : Effect Reference := fun h final out =>
  ∃ ctx env, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧
    EnvironmentRecords.Lookup δ ctx.realm n strict h (some env) final out

theorem run_resolve :
    run δ (resolveBinding n strict) = resolve δ n strict := by
  funext h final out
  exact propext EnvironmentRecords.resolve_iff

def initial (δ : Dispatch) (r : Realm) (n : JSString) : AssignmentRhs → Effect Value
  | .anonymous _ named => run δ (named n)
  | .expression eval => evaluateValue δ r eval

theorem run_initial (rhs : AssignmentRhs) :
    run δ (rhs.evaluate r (some n)) = initial δ r n rhs := by
  cases rhs <;> first | rfl | exact run_eval _

def finishBinding (δ : Dispatch) (r : Realm) (ref : Reference) (kind : Option DisposeKind)
    (v : Value) : Effect Unit :=
  match kind with
  | none => initBinding δ ref v
  | some dispose =>
    match ref.base with
    | .binding env _ =>
      followed (followed (acquire δ r dispose v) (push env)) fun _ => initBinding δ ref v
    | _ => unavailable

/-- The initializer can run arbitrary code, so the lexical environment
for a pattern is taken from the resulting heap. -/
def lexical (δ : Dispatch) (r : Realm) (strict : Bool) (kind : Option DisposeKind) :
    BindingItem → Effect Unit
  | .identifier n init =>
    followed (resolve δ n strict) fun ref =>
    followed (match init with
      | none => success .undefined
      | some rhs => initial δ r n rhs) (finishBinding δ r ref kind)
  | .pattern eval bindPattern =>
    followed (evaluateValue δ r eval) fun value h final out =>
      ∃ ctx, h.contexts.head? = some ctx ∧ Runs δ h (bindPattern value ctx.lexical) final out

def variableAction (δ : Dispatch) (r : Realm) (strict : Bool) : BindingItem → Effect Unit
  | .identifier _ none => success ()
  | .identifier n (some rhs) =>
    followed (resolve δ n strict) fun ref =>
    followed (initial δ r n rhs) (put δ r (.ref ref))
  | .pattern eval bindPattern =>
    followed (evaluateValue δ r eval) fun value => run δ (bindPattern value none)

theorem lexical_action :
    run δ (lexicalStep r strict kind item) = lexical δ r strict kind item := by
  rcases item with ⟨name,init⟩|⟨eval,p⟩
  · simp only [lexicalStep,lexical,Bind.bind,run_bind,run_resolve]
    congr 1
    funext ref
    cases init <;> simp only [pure,run_bind,run_done,run_initial] <;> congr 1 <;> funext value
    all_goals
      rcases ref with ⟨(_|_|_),_⟩ <;> cases kind <;>
        simp only [finishBinding,run_bind,run_resource,run_missing,Ecma262.Runtime.ReferenceRecords.followed_unavailable,run_initialize]
  · simp only [lexicalStep,lexical,Bind.bind,run_bind,run_eval]
    congr 1
    funext value h final out
    rw [← run_bind]
    exact propext EnvironmentRecords.context_iff

theorem var_action :
    run δ (varStep r strict item) = variableAction δ r strict item := by
  rcases item with ⟨n,_|rhs⟩|⟨e,p⟩ <;>
    simp only [varStep,variableAction,Bind.bind,pure,run_bind,run_done,run_resolve,
      run_initial,run_put,run_eval]

theorem lexical_statement (items : List BindingItem) :
    run δ (lexicalDeclaration r strict kind items) =
      steps (lexical δ r strict kind) (.normal none) items := by
  simp only [run_lexical,lexical_action]

theorem variable_statement (items : List BindingItem) :
    run δ (variableStatement r strict items) =
      steps (variableAction δ r strict) (.normal none) items := by
  simp only [run_var,var_action]

open EnvironmentRecords

/-- ResolveBinding in a declaration's own scope is infallible. The
new binding shadows all outer records during its own initializer. -/
theorem resolve_local {ctx : ExecutionContext} {c : Container} {d : Declarative}
    (head : h.contexts.head? = some ctx) (localEnv : ctx.lexical = some env)
    (record : h.envs env = some (c.embed d)) (present : d.hasBinding n = true) :
    resolve δ n strict h final out ↔
      final = h ∧ out = .ok ⟨.binding env n,strict⟩ := by
  have test : lexicalTest n (c.embed d) = some true := by
    cases c <;> simp [lexicalTest,Container.embed,ModuleEnv.hasBinding,present]
  simp [resolve,head,localEnv,lookup_cut record test]

theorem bare_let {ctx : ExecutionContext} {c : Container} {d : Declarative}
    (head : h.contexts.head? = some ctx) (localEnv : ctx.lexical = some env)
    (record : h.envs env = some (c.embed d)) (free : c.unlinked n)
    (waiting : d.bindings n = some ⟨.mutableBinding false,none⟩) :
    Runs δ h (lexicalStep r strict none (.identifier n none)) final out ↔
      final = store h env (c.embed (d.put n (some ⟨.mutableBinding false,some .undefined⟩))) ∧
      out = .ok () := by
  have present : d.hasBinding n := by simp [Declarative.hasBinding,waiting]
  change run δ _ h final out ↔ _
  rw [lexical_action,lexical,followed]
  simp [resolve_local head localEnv record present,followed_success,finishBinding,and_assoc,initBinding,
    run,Container.initialize_iff record free waiting]

/-- The record retrieved after any disposer getter has the new resource
appended before the binding is initialized. The update preserves the
record's remaining fields and every other environment. -/
theorem push_initialize {c : Container} {d : Declarative} {k : BindingKind}
    (record : h.envs env = some (c.embed d)) (free : c.unlinked n)
    (waiting : d.bindings n = some ⟨k,none⟩) (resource : DisposableResource) :
    followed (push env (some resource))
      (fun _ => initBinding δ ⟨.binding env n,strict⟩ v) h final out ↔
      final = store h env (c.embed
        ({d with resources := d.resources ++ [resource]}.put n (some ⟨k,some v⟩))) ∧
      out = .ok () := by
  let updated := {d with resources := d.resources ++ [resource]}
  have wait : updated.bindings n = some ⟨k,none⟩ := waiting
  have live : (store h env (c.embed updated)).envs env = some (c.embed updated) := at_store
  simp [followed,push_at record,initBinding,run]
  exact (Container.initialize_iff live free wait).trans (by rw [replace])

/-- In a properly instantiated lexical scope the initializer is evaluated
against the original heap, and its result targets the already resolved
binding even if evaluation changes the running context. -/
theorem local_step {ctx : ExecutionContext} {c : Container} {d : Declarative}
    (head : h.contexts.head? = some ctx) (localEnv : ctx.lexical = some env)
    (record : h.envs env = some (c.embed d)) (present : d.hasBinding n = true) :
    Runs δ h (lexicalStep r strict kind (.identifier n (some rhs))) final out ↔
      followed (initial δ r n rhs)
        (finishBinding δ r ⟨.binding env n,strict⟩ kind) h final out := by
  change run δ _ h final _ ↔ _
  rw [lexical_action,lexical,followed]
  simp only [resolve_local head localEnv record present,Except.ok.injEq,reduceCtorEq]
  simp [and_assoc]

/-- A throw while finding the disposal method propagates from its final
heap. Neither the append nor initialization runs on this path. -/
theorem acquisition_failure {ctx : ExecutionContext} {c : Container} {d : Declarative}
    {dispose : DisposeKind} {mid : Heap} {error : Abrupt}
    (head : h.contexts.head? = some ctx) (localEnv : ctx.lexical = some env)
    (record : h.envs env = some (c.embed d)) (present : d.hasBinding n = true)
    (init : initial δ r n rhs h mid (.ok v))
    (failed : acquire δ r dispose v mid final (.error error)) :
    Runs δ h (lexicalStep r strict (some dispose) (.identifier n (some rhs))) final (.error error) := by
  apply (local_step head localEnv record present).mpr
  apply followed_error.mpr
  refine .inr ⟨mid,v,init,?_⟩
  simp only [finishBinding,followed_error]
  exact .inl (.inl failed)

/-- Var resolution can traverse a with-object environment. Its traps can
fail before the initializer runs. An already resolved reference is used
for the final PutValue even when the RHS has observable effects. -/
theorem var_abrupt :
    Runs δ h (varStep r strict (.identifier n (some rhs))) final (.error error) ↔
      resolve δ n strict h final (.error error) ∨
      ∃ before ref, resolve δ n strict h before (.ok ref) ∧
        (initial δ r n rhs before final (.error error) ∨
          ∃ after value, initial δ r n rhs before after (.ok value) ∧
            put δ r (.ref ref) value after final (.error error)) := by
  change run δ _ h final _ ↔ _
  simp only [var_action,variableAction,followed_error]

end Ecma262.Runtime.DeclarationAudit
