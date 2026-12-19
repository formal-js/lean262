module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries
open Grammar ScriptSyntax ReferenceRecords
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {ctx : Context} {x code : Node} {path : List Nat} {program : ScriptBody}
    {ts : Stream} {ρ : Env} {δ : Dispatch} {h f : Heap} {res : Outcome Completion}

/-- Every declaration also has a binding-by-binding characterization.
Abrupt evaluation of the current binding stops the remaining effects. -/
theorem Action.effects (a : Action ctx program) (δ : Dispatch) :
    ∃ items : BindingList,
      (program.variables.flatMap IR.VarDecl.names = DeclarationAudit.names items ∧
        program.lexical = [] ∧ run δ (program.run ctx.realm) =
          DeclarationAudit.steps (DeclarationAudit.variableAction δ ctx.realm ctx.cfg.strict)
            (.normal none) ((bindingItems items).map (·.denote ctx.realm))) ∨
      ∃ kind, DeclarationAudit.disposing kind = false ∧
        DeclarationAudit.accepted kind items = true ∧
        program.lexical = (DeclarationAudit.names items).map
          (fun n => ⟨n,DeclarationAudit.constant kind⟩) ∧ program.variables = [] ∧
        run δ (program.run ctx.realm) = DeclarationAudit.steps
          (DeclarationAudit.lexical δ ctx.realm ctx.cfg.strict (DeclarationAudit.mode ctx.realm kind))
          (.normal none) ((bindingItems items).map (·.denote ctx.realm)) := by
  cases a with
  | var items =>
    refine ⟨items,.inl ⟨?_,rfl,?_⟩⟩
    · simp only [variables,List.flatMap_map,IR.VarDecl.names,DeclarationAudit.names]
    · change run δ (variableStatement ctx.realm ctx.cfg.strict
        (IR.Binding.denoteAll ctx.realm (bindingItems items))) = _
      rw [IR.Binding.denoteAll_eq]
      exact DeclarationAudit.variable_statement _
  | lex kind items normal good =>
    refine ⟨items,.inr ⟨kind,normal,good,rfl,rfl,?_⟩⟩
    change run δ (lexicalDeclaration ctx.realm ctx.cfg.strict
      (IR.Dispose.denoteOpt ctx.realm (DeclarationAudit.disposal kind))
      (IR.Binding.denoteAll ctx.realm (bindingItems items))) = _
    rw [DeclarationAudit.disposal_denote,IR.Binding.denoteAll_eq]
    exact DeclarationAudit.lexical_statement _

theorem Body.names (cert : Body ctx code path program) :
    lexicallyDeclaredNames code = .ok (program.lexical.map LexicalName.name) ∧
    varDeclaredNames code = .ok (program.variables.flatMap IR.VarDecl.names) := by
  obtain ⟨ts,ρ,us,σ,xs,rfl,contents⟩ := cert.source
  cases contents with
  | nil => exact ⟨rfl,rfl⟩
  | @some _ list parts order =>
    obtain ⟨st,env,ns,rfl⟩ := order.shape
    obtain ⟨l,el,ll,vl⟩ := order.names
    unfold lexicallyDeclaredNames varDeclaredNames
    have eq : Declarations.scopes (.production .ClassStaticBlockBody ts ρ
        [.production .ClassStaticBlockStatementList us σ [.production .StatementList st env ns]]) =
        .ok (Declarations.Scopes.same l.top) := by
      change (do return Declarations.Scopes.same (← Declarations.scopes _).top :
        Declarations.Result) = _
      rw [el]; rfl
    rw [eq]
    exact ⟨ll,vl⟩

theorem Body.tag (cert : Body ctx code path program) :
    code.symbol = some .ClassStaticBlockBody := by
  obtain ⟨_,_,_,rfl⟩ := cert.input.shape
  rfl

theorem Body.translated (cert : Body ctx code path program) :
    translateBody ctx.realm ctx.cfg ctx.opts code path = .ok (.body program) := by
  have full := cert.input.valid.complete
  have covers : runtimeCoversReady code = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete full,full]
  have off : Tail.functionRoot ctx.cfg.strict code = false := by
    rw [Tail.functionRoot,cert.tag]
    cases ctx.cfg.strict <;> rfl
  simp only [translateBody,covers,Bool.not_true,Bool.false_eq_true,ite_false,off]
  exact cert.compiled

/-- The empty static block returns the value undefined, whereas the
statement list consisting solely of a semicolon has an empty completion
value. For nonempty lists the ordinary StatementList rules apply. -/
def Evaluation (ctx : Context) (code : Node) (path : List Nat) (δ : Dispatch)
    (h f : Heap) (res : Outcome Completion) :=
  ∃ ts ρ us σ xs, code =
      .production .ClassStaticBlockBody ts ρ [.production .ClassStaticBlockStatementList us σ xs] ∧
    ((xs = [] ∧ f = h ∧ res = .ok (.normal (some .undefined))) ∨
      ∃ list as, xs = [list] ∧ Order ctx list (0::0::path) as ∧
        match res with
        | .ok (.normal w) => StatementAudit.Through δ h none (as.map (·.run ctx.realm)) f w
        | _ => StatementAudit.Stopped δ h (as.map (·.run ctx.realm)) none f res)

private theorem list_runs (as : List ScriptBody) :
    Runs δ h ((ScriptBody.list as).run ctx.realm) f res ↔
      match res with
      | .ok (.normal w) => StatementAudit.Through δ h none (as.map (·.run ctx.realm)) f w
      | _ => StatementAudit.Stopped δ h (as.map (·.run ctx.realm)) none f res := by
  rw [show (ScriptBody.list as).run ctx.realm = sequence (as.map (·.run ctx.realm)) by
    simp [ScriptBody.list,ScriptBody.run,IR.Stmt.denote,List.map_map,Function.comp_def]]
  exact StatementAudit.sequence_iff

theorem Body.runs (cert : Body ctx code path program) :
    Runs δ h (program.run ctx.realm) f res ↔ Evaluation ctx code path δ h f res := by
  constructor
  · intro run
    obtain ⟨ts,ρ,us,σ,xs,rfl,contents⟩ := cert.source
    refine ⟨_,_,_,_,_,rfl,?_⟩
    cases contents with
    | nil => cases run; exact .inl ⟨rfl,rfl,rfl⟩
    | some order => exact .inr ⟨_,_,rfl,order,(list_runs _).mp run⟩
  · rintro ⟨ts,ρ,us,σ,xs,rfl,record⟩
    obtain ⟨_,_,_,_,_,eq,contents⟩ := cert.source
    cases eq
    rcases record with ⟨rfl,rfl,rfl⟩ | ⟨list,as,rfl,order,run⟩
    · cases contents
      exact .done
    · have inferred := Contents.some (path := 0::path) order
      have a := contents.compiled (ts := us) (ρ := σ)
      have b := inferred.compiled (ts := us) (ρ := σ)
      have same := Piece.body.inj (Except.ok.inj (a.symm.trans b))
      rw [same]
      exact (list_runs _).mpr run

/-- The class compiler checks the syntactic body at slot 2. The
synthetic function compiler revisits this stored body at its own body
slot 1. Both calls have a certificate at their own template-site paths. -/
theorem Block.recompile (cert : Block ctx x code) (path : List Nat)
    (aligned : Classes.Fields.closureConfig ctx.realm (.ofConfig ctx.cfg) = ctx.cfg)
    (active : ExecutionContext) (env : EnvId) (stack : ContextStack) :
    let slots := ClassAudit.synthetic code path (.ofConfig ctx.cfg) active env stack
    ∃ checked program, Body ctx code (2::path) checked ∧ Body ctx code (1::path) program ∧
      compileFunction ctx.realm slots ctx.opts = .ok ⟨[],program.denote ctx.realm⟩ ∧
      ∀ δ fn args, run δ (evaluateFunctionBody ctx.realm fn slots ⟨[],program.denote ctx.realm⟩ args) =
        ClassAudit.staticExecution δ ctx.realm
          (functionDeclarationInstantiation ctx.realm fn slots ⟨[],program.denote ctx.realm⟩ [])
          (program.run ctx.realm) := by
  intro slots
  have same : slots.config ctx.realm = ctx.cfg := aligned
  obtain ⟨_,checked⟩ := cert.bodies (2::path)
  obtain ⟨program,body⟩ := cert.bodies (1::path)
  refine ⟨_,_,checked,body,?_,fun _ _ args => ClassAudit.run_static_body args _ rfl body.tag⟩
  apply ClassAudit.compile_static rfl rfl body.tag rfl
  · rfl
  · rw [same]
    exact body.translated

/-- ClassElementEvaluation only creates the synthetic method. It uses
the constructor as home object and defers body execution to the static
initialization pass. -/
theorem Block.definition (cert : Block ctx x code) (path : List Nat)
    (δ : Dispatch) (proto ctor : ObjectId) (ts : Stream) (ρ : Env) :
    let site := Node.production .ClassElement ts ρ [x]
    let value := IR.ClassElement.mk site (.block code (0::path))
    Gives ctx path site (.elements [value]) ∧ isStatic site = true ∧
      classElementKind site = .nonConstructorMethod ∧
      ClassAudit.step δ (.ofConfig ctx.cfg) proto ctor (value.denote ctx.realm) =
        followed (ClassAudit.closure δ ctor code (0::path) (.ofConfig ctx.cfg))
          (fun fn => success (.block ⟨fn⟩)) := by
  obtain ⟨_,_,_,rfl⟩ := cert.input.shape
  refine ⟨?_,rfl,rfl,?_⟩
  · unfold Gives
    rw [ClassAudit.compile_at (ps := [.member (.block code (0::path))]) .ClassElement (by decide) (by decide) trivial]
    · rfl
    · simp only [LoopAudit.pieces,Bool.false_and,
        show (NT.ClassElement == .IfStatement) = false from rfl,Bool.false_eq_true,ite_false]
      exact DeclarationAudit.children_cons (cert.compiled (0::path)) DeclarationAudit.children_nil
  · simp only [ClassAudit.step,ClassAudit.element,ClassAudit.run_closure]
    rfl

end Ecma262.Runtime.ExpressionCoverage.StaticSeries
