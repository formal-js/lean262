module

public import Ecma262.Runtime.ForOfAudit.Environment

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open ReferenceRecords
open ArgumentAudit (inspect run_inspect)
open LoopAudit (allocateEnv instantiate reify scope)
open DeclarationAudit (resolve push)

variable {δ : Dispatch} {r : Realm} {outer : Option EnvId} {v : Value} {stmt : Statement}
  {w : Option AwaitOp} {h mid final : Heap} {name : JSString} {expr : Evaluation} {strict : Bool}

/-- A fresh scope for each binding, with disposal of its resources before
restoration of the caller's lexical environment, also on abrupt completion. -/
def lexicalStep (δ : Dispatch) (r : Realm) (outer : Option EnvId) (names : List JSString)
    (constant : Bool) (init : EnvId → Effect Unit) (stmt : Statement) (w : Option AwaitOp) :
    Effect Completion :=
  followed (allocateEnv outer) fun env =>
  followed (instantiate δ env constant names) fun _ =>
  scope δ r env w (followed (init env) fun _ => run δ stmt)

theorem run_lexical (names : List JSString) (constant : Bool) (init : EnvId → Program Unit) :
    run δ (forLexicalStep r outer names constant init stmt w) =
      lexicalStep δ r outer names constant (fun env => run δ (init env)) stmt w := by
  simp only [forLexicalStep,Bind.bind,run_bind,LoopAudit.run_allocate,LoopAudit.run_instantiate,
    LoopAudit.run_scope,lexicalStep]

def single (δ : Dispatch) (r : Realm) (name : JSString) (strict : Bool)
    (dispose : Option DisposeKind) (v : Value) (env : EnvId) : Effect Unit :=
  followed (resolve δ name strict) fun ref =>
    match dispose with
    | none => initBinding δ ref v
    | some k => followed (followed (DeclarationAudit.acquire δ r k v) (push env)) fun _ => initBinding δ ref v

def assignment (δ : Dispatch) (r : Realm) (expr : Evaluation) (web : Bool) (v : Value)
    (stmt : Statement) : Effect Completion :=
  inspect (run δ expr) fun result =>
    if web then ReferenceRecords.failure .referenceError
    else inspect (match result with
      | .error err => run δ (.fail err : Statement)
      | .ok ref => followed (put δ r ref v) (fun _ => run δ stmt)) (reify r)

def targetStep (δ : Dispatch) (r : Realm) (outer : Option EnvId) (target : ForTarget)
    (v : Value) (stmt : Statement) (w : Option AwaitOp) : Effect Completion :=
  match target with
  | .reference expr web => assignment δ r expr web v stmt
  | .pattern bindPattern =>
    inspect (followed (run δ (bindPattern v)) fun _ => run δ stmt) (reify r)
  | .lexical name constant strict dispose =>
    lexicalStep δ r outer [name] (constant || dispose.isSome)
      (single δ r name strict dispose v) stmt w
  | .lexicalPattern names constant dispose bindPattern =>
    lexicalStep δ r outer names (constant || dispose.isSome) (fun env =>
      match dispose with
      | none => run δ (bindPattern v (some env))
      | some _ => ReferenceRecords.failure .syntaxError) stmt w

theorem run_target (target : ForTarget) :
    run δ (forStep r outer target v stmt w) = targetStep δ r outer target v stmt w := by
  cases target with
  | reference e web =>
    simp only [forStep,Bind.bind,run_inspect,targetStep,assignment]
    congr 1
    funext response
    cases web
    · cases response
      · exact LoopAudit.run_completed _
      · simp only [Bool.false_eq_true,ite_false,LoopAudit.run_completed,
          Program.bind,run_bind,run_put]
    · exact run_raise _
  | pattern p =>
    simp only [forStep,targetStep,LoopAudit.run_completed,Bind.bind,run_bind]
  | lexical n constant strict dispose =>
    cases dispose <;> simp only [forStep,targetStep,run_lexical,Bind.bind,run_bind,
      DeclarationAudit.run_resolve,DeclarationAudit.run_resource,run_initialize] <;> rfl
  | lexicalPattern ns constant dispose p =>
    cases dispose <;> simp only [forStep,targetStep,run_lexical,
      forDeclarationBindingInitialization,run_raise]

/-- The special web assignment target is evaluated for effects. The draft
then requires a direct ReferenceError, including when that evaluation
gave an abrupt completion. This error bypasses IteratorClose. -/
theorem web_error :
    Runs δ h (forStep r outer (.reference expr true) v stmt w) final out ↔
      (∃ result, Runs δ h expr final result) ∧ out = .error (.fault .referenceError) := by
  change run δ _ _ _ _ ↔ _
  rw [run_target]
  constructor
  · rintro ⟨_,_,ran,rfl,rfl⟩
    exact ⟨⟨_,ran⟩,rfl⟩
  · rintro ⟨⟨_,ran⟩,rfl⟩
    exact ⟨_,_,ran,rfl,rfl⟩

theorem var_reference :
    targetStep δ r outer (forBinding name strict) v stmt w =
      assignment δ r (do return .ref (← resolveBinding name strict)) false v stmt := rfl

end Ecma262.Runtime.ForOfAudit
