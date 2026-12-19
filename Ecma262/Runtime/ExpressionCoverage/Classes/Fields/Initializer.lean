module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Fields.Compiler
public import Ecma262.Runtime.ClassAudit.Closure
public import Ecma262.Runtime.ClassAudit.Elements

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Fields
open Grammar ScriptSyntax LoopAudit ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x code rhs : Node} {path : List Nat} {e : Syntax.Expr}
    {slots : FunctionSlots} {key : Key ⊕ PrivateName} {δ : Dispatch}
    {name : IR.MethodKey} {init : Option Node}

theorem Initializer.translate (h : Initializer ctx code path rhs e) :
    translateBody ctx.realm ctx.cfg ctx.opts code (1::path) = .ok (.expr e) := by
  have full := h.input.valid.complete
  have covers : runtimeCoversReady code = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete full,full]
  have off : Tail.functionRoot ctx.cfg.strict code = false := by
    obtain ⟨_,_,_,rfl,_⟩ := h.shape
    cases ctx.cfg.strict <;> rfl
  simp only [translateBody,covers,Bool.not_true,Bool.false_eq_true,ite_false,off]
  exact h.compiled

/-- Runtime-created slots use the real empty FormalParameters production.
The class's stored flags are interpreted by FunctionSlots.config. -/
def slotsFor (code : Node) (path : List Nat) (flags : SourceFlags)
    (active : ExecutionContext) (env : EnvId) (stack : ContextStack)
    (key : Key ⊕ PrivateName) : FunctionSlots :=
  {ClassAudit.synthetic code path flags active env stack with fieldInitializerName := some key}

def closureConfig (r : Realm) (flags : SourceFlags) : Config :=
  {strict := true,annexB := r.browser || flags.annexB,moduleGoal := flags.moduleGoal}

theorem script_flags (r : Realm) (opts : Options) (root : Node) :
    let c := (strict (ExpressionCoverage.script r opts root)).cfg
    closureConfig r (.ofConfig c) = c := by
  simp [ExpressionCoverage.script,strict,SourceFlags.ofConfig,closureConfig,
    StatementAudit.config,StatementAudit.base]

theorem Initializer.recompile (h : Initializer ctx code path rhs e)
    (aligned : slots.config ctx.realm = ctx.cfg) (body : slots.code = code)
    (params : slots.params = emptyMethodParams) (site : slots.site.path = path)
    (stored : slots.fieldInitializerName = some key) :
    compileFunction ctx.realm slots ctx.opts = .ok (ClassAudit.fieldCode ctx.realm [] key e) := by
  apply ClassAudit.compile_initializer stored
  · rw [params]
    generalize slots.config ctx.realm = cfg
    rcases cfg with ⟨_,_,s,_,_,_⟩
    cases s <;> rfl
  · rw [aligned,body,site]
    exact h.translate

/-- The expression checked in the class and the one recompiled in the
initializer closure are the very same expression record, including its
NamedEvaluation hook. This also fixes the path used by nested templates. -/
theorem Initializer.call (h : Initializer ctx code path rhs e)
    (aligned : closureConfig ctx.realm (.ofConfig ctx.cfg) = ctx.cfg)
    (active : ExecutionContext) (env : EnvId) (stack : ContextStack)
    (key : Key ⊕ PrivateName) (fn : ObjectId) (args : List Value) (δ : Dispatch) :
    let slots := slotsFor code path (.ofConfig ctx.cfg) active env stack key
    let compiled := ClassAudit.fieldCode ctx.realm [] key e
    compileFunction ctx.realm slots ctx.opts = .ok compiled ∧
    run δ (evaluateFunctionBody ctx.realm fn slots compiled args) =
      ClassAudit.initializer δ ctx.realm key e :=
  ⟨h.recompile aligned rfl rfl rfl rfl,ClassAudit.run_initializer_body args rfl⟩

/-- Evaluation of a field definition evaluates its key and constructs
the closure. The initializer is called later by DefineField. -/
theorem Field.definition (h : Field ctx x path name init)
    (home : ObjectId) (δ : Dispatch) :
    ∃ item, Objects.Gives ctx path x (.member item) ∧
      run δ (classElementEvaluation (item.denote ctx.realm) home (.ofConfig ctx.cfg)) =
        followed (ClassAudit.field δ home (name.denote ctx.realm) init path (.ofConfig ctx.cfg))
          (fun f => success (.field f)) :=
  ⟨.field name init path,h.compiled,ClassAudit.run_element _⟩

theorem Field.initializer (h : Field ctx x path name (some code))
    (aligned : closureConfig ctx.realm (.ofConfig ctx.cfg) = ctx.cfg) :
    ∃ rhs e, Initializer ctx code path rhs e ∧
      ∀ active env stack key fn args δ,
        let slots := slotsFor code path (.ofConfig ctx.cfg) active env stack key
        let compiled := ClassAudit.fieldCode ctx.realm [] key e
        compileFunction ctx.realm slots ctx.opts = .ok compiled ∧
        run δ (evaluateFunctionBody ctx.realm fn slots compiled args) =
          ClassAudit.initializer δ ctx.realm key e := by
  obtain ⟨rhs,e,proof⟩ := h.body code rfl
  exact ⟨rhs,e,proof,proof.call aligned⟩

end Ecma262.Runtime.ExpressionCoverage.Classes.Fields
