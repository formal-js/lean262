module

public import Ecma262.Runtime.ArrowAudit.Concise
public import Ecma262.Runtime.ArrowAudit.Closure
public import Ecma262.Runtime.ArgumentAudit.Completion
public import Ecma262.Runtime.JSONEvaluation

@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open Grammar ScriptSyntax ReferenceRecords
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {δ : Dispatch}
    {nt : NT} {tree head params body : Node} {ts es l u : Grammar.Stream} {ρ σ : Env}
    {f : Frame} {e : Syntax.Expr} {async : Bool} {s : FunctionSlots} {fn : ObjectId}
    {ctx : ExecutionContext} {env : EnvId} {h : Heap} {t : OrdinaryFunctionSyntax}

/-- The invocation re-translates the parameter node actually stored
in [[FormalParameters]]. For a parenthesized async arrow that node is
one level below the header used by the enclosing compiler. -/
theorem compiled (form : Body s.asynchronous s.code) (field : s.fieldInitializerName = none)
    (header : translateBody r (s.config r) opts s.params (0::s.site.path) = .ok (.params ps))
    (code : translateBody r (s.config r) opts s.code (1::s.site.path) = .ok (.body b))
    (legacy : withLegacySites (s.config r) opts s.code (1::s.site.path) b = .ok b') :
    compileFunction r s opts = .ok ⟨ps,b'.denote r⟩ := by
  have goals : s.code.symbol.any
      (if s.asynchronous then [NT.AsyncFunctionBody,.AsyncConciseBody,.AsyncGeneratorBody]
       else [.FunctionBody,.ConciseBody,.GeneratorBody,.ClassStaticBlockBody]).contains = true := by
    generalize s.asynchronous = a, s.code = node at form ⊢
    cases a <;> cases form <;> rfl
  unfold compileFunction compileFunctionData
  dsimp only
  simp only [header,field,goals,code,Bind.bind,Except.bind,ite_true,legacy]
  rfl

theorem called (live : h.objects fn = some c)
    (kind : c.flavor = .function s) (origin : c.realm = some r)
    (code : compileFunction r s opts = .ok program) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (invoke fn (.call recv args)) final out ↔
      Runs (ecmaDispatch initial opts host policy) h (ordinaryCall r fn s program recv args) final out := by
  rw [Conventions.method_iff]
  have dispatch : (ecmaDispatch initial opts host policy).body h.contexts fn c (.call recv args) =
      some (ordinaryCall r fn s program recv args) := by
    simp [ecmaDispatch,kind,functionBody,origin,code,Except.toOption]
  constructor
  · rintro ⟨_,_,found,eq,run⟩
    rw [live] at found
    cases found
    rw [dispatch] at eq
    cases eq
    exact run
  · exact fun run => ⟨c,_,live,dispatch,run⟩

theorem receiver_ignored (h : Heap) (ctx : ExecutionContext) (env : EnvId)
    (t : OrdinaryFunctionSyntax) (r : Realm) (fn : ObjectId) (code : FunctionCode)
    (recv : Value) (args : List Value) :
    let slots := closure h ctx env t
    ordinaryCall r fn slots code recv args = (do
      let callee ← prepareForOrdinaryCall r fn slots none
      withContext callee (exposeThrow r (evaluateFunctionBody r fn slots code args))) := by
  rfl

theorem sync_expression (body : s.code = expression false ts ρ es σ f)
    (field : s.fieldInitializerName = none) (mode : s.asynchronous = false)
    (ps : List Parameter) (e : Syntax.Expr) (args : List Value) :
    evaluateFunctionBody r fn s ⟨ps,(returning e).denote r⟩ args = (do
      functionDeclarationInstantiation r fn s ⟨ps,(returning e).denote r⟩ args
      evalValue r (e.eval r)) := by
  unfold evaluateFunctionBody
  rw [field,body,mode]
  change Program.bind _ _ = Program.bind _ _
  congr 1
  funext _
  change Program.bind (Program.bind (evalValue r (e.eval r)) _) _ = _
  rw [Program.bind_assoc]
  exact JSON.LiteralEvaluation.bind_done _

theorem sync_block (body : s.code = block false ts ρ l f u)
    (field : s.fieldInitializerName = none) (mode : s.asynchronous = false)
    (code : FunctionCode) (args : List Value) :
    evaluateFunctionBody r fn s code args = (do
      functionDeclarationInstantiation r fn s code args
      match ← evaluateFunctionStatementList r code.body with
      | .normal _ => return .undefined
      | .returnValue v => return v
      | .throw v => .fail (.thrown v)
      | _ => required none) := by
  unfold evaluateFunctionBody
  rw [field,body,mode]
  rfl

theorem async_expression (body : s.code = expression true ts ρ es σ f)
    (field : s.fieldInitializerName = none) (mode : s.asynchronous = true)
    (ps : List Parameter) (e : Syntax.Expr) (args : List Value) :
    evaluateFunctionBody r fn s ⟨ps,(returning e).denote r⟩ args = (do
      let cap ← newIntrinsicCapability r
      startAsyncBody r cap (functionDeclarationInstantiation r fn s ⟨ps,(returning e).denote r⟩ args)
        (returnStatement r (some (e.eval r)))) := by
  unfold evaluateFunctionBody evaluateAsyncFunctionBody
  rw [field,body,mode]
  rfl

theorem async_block (body : s.code = block true ts ρ l f u)
    (field : s.fieldInitializerName = none) (mode : s.asynchronous = true)
    (code : FunctionCode) (args : List Value) :
    evaluateFunctionBody r fn s code args = (do
      let cap ← newIntrinsicCapability r
      startAsyncBody r cap (functionDeclarationInstantiation r fn s code args)
        (evaluateFunctionStatementList r code.body (some (await r)))) := by
  unfold evaluateFunctionBody evaluateAsyncFunctionBody
  rw [field,body,mode]
  rfl

/-- AsyncFunctionStart can finish or suspend. AsyncRun carries the
resumption and promise settlement rules in either case. -/
theorem start (cap : PromiseCapability) (stmt : Statement) :
    Runs δ h (asyncFunctionStart cap stmt) final out ↔
      ∃ caller, h.contexts.head? = some caller ∧ AsyncRun δ h caller cap stmt final ∧ out = .ok () := by
  constructor
  · intro run
    cases run with
    | step read next =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence read
      obtain ⟨caller,top,exec⟩ := EnvironmentRecords.required_iff.mp next
      cases exec with
      | startAsync step tail => cases tail; exact ⟨_,top,step,rfl⟩
  · rintro ⟨caller,top,exec,rfl⟩
    exact .step .contexts (EnvironmentRecords.required_iff.mpr ⟨_,top,.startAsync exec .done⟩)

def settle (δ : Dispatch) (r : Realm) (cap : PromiseCapability) (stmt : Statement) :
    Outcome Unit → Effect Value
  | .error err => followed (run δ (thrownValue r err)) fun thrown =>
      followed (run δ (call (.object cap.reject) .undefined [thrown])) fun _ =>
        success (.object cap.promise)
  | .ok () => fun h final out =>
      ∃ caller, h.contexts.head? = some caller ∧
        AsyncRun δ h caller cap (completed r stmt) final ∧ out = .ok (.object cap.promise)

/-- Abrupt parameter instantiation rejects the new promise. On success
the expression or statement list starts in the post-instantiation
context. Both paths return the capability's promise. -/
theorem start_body (r : Realm) (cap : PromiseCapability) (init : Program Unit) (stmt : Statement) :
    run δ (startAsyncBody r cap init stmt) =
      ArgumentAudit.inspect (run δ init) (settle δ r cap stmt) := by
  unfold startAsyncBody
  simp only [Bind.bind,ArgumentAudit.run_inspect]
  congr 1
  funext outcome
  cases outcome with
  | error err =>
    simp only [settle,run_bind,pure,run_done]
  | ok value =>
    funext before after answer
    apply propext
    rw [run_bind]
    constructor
    · rintro (⟨_,_,step,last⟩|⟨_,bad,_⟩)
      · obtain ⟨caller,top,exec,_⟩ := (start ..).mp step
        cases last
        exact ⟨caller,top,exec,rfl⟩
      obtain ⟨_,_,_,eq⟩ := (start ..).mp bad
      contradiction
    · rintro ⟨_,top,exec,rfl⟩
      exact .inl ⟨_,(),(start ..).mpr ⟨_,top,exec,rfl⟩,.done⟩

end Ecma262.Runtime.ArrowAudit
