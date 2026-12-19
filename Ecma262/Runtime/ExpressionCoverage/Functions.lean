module

public import Ecma262.Runtime.ExpressionCoverage.Functions.Parameters
public import Ecma262.Runtime.StatementAudit.Hoistable.Empty

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Functions
open Grammar ASI SourceAgreement.Localization Layouts ParameterAudit
open StatementAudit.Bindings (Retained)
open SourceCode ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : NT} {x y n : Node} {xs ys : List Node} {ts : Grammar.Stream}
  {ρ : Env} {c cfg : Config} {r : Realm} {opts : Options} {src : Source} {path : List Nat}

open AnnexC StrictMode
variable {d : Form} {addr : List Nat}

/-- The only compilation premises are parameters and the FunctionBody
in the definition's own strictness and tail context. The static checks
come from the source traversal for an accepted Script. -/
def Ready (ctx : Context) (x : Node) : Prop :=
  ∀ d : Form, x = d.node → d.Good →
    Static ctx d ∧ ∀ path, ∃ program, Inputs ctx path d program

theorem metadata (d : Form) (ctx : Context) (path : List Nat) :
    Metadata ctx d.node (d.output ctx.cfg path) := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- A parsed name disables NamedEvaluation. For anonymous expressions
the callback remains present for the enclosing naming site. -/
theorem inference (input : Valid ctx d.node) (path : List Nat) :
    (d.output ctx.cfg path).functionDefinition = true ∧
    (d.output ctx.cfg path).isAnonymousFunctionDefinition = d.binding.isNone := by
  cases id : d.binding with
  | none =>
    have missing : d.parts.name = none := by
      simp [GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name,id]
    rw [Form.output,missing]
    cases d.generator <;> exact ⟨rfl,rfl⟩
  | some f =>
    obtain ⟨_,s,read⟩ := name_checks input id
    have named : d.parts.name = some s := by
      simp [GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name,id,read]
    rw [Form.output,named]
    cases d.generator <;> exact ⟨rfl,rfl⟩

theorem typed (p : Input ctx k x) (m : k ∈ kinds) (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨d,rfl,good⟩ := shape p m
  obtain ⟨checks,more⟩ := children d rfl good
  intro path tail
  obtain ⟨program,h⟩ := more path
  exact ⟨_,compile good p.valid checks h tail,metadata _ _ _⟩

def Body (ctx : Context) (d : Form) (path : List Nat) : Prop :=
  ∃ program : ScriptBody,
    LoopAudit.compile ctx.realm ctx.opts d.body (1::path) (d.inner ctx.cfg) (d.bodyTail ctx.cfg) =
      .ok (.body program) ∧
    lexicallyDeclaredNames d.body = .ok (program.lexical.map LexicalName.name) ∧
    varDeclaredNames d.body = .ok (program.variables.flatMap IR.VarDecl.names) ∧
    program.freeBreak = false ∧ program.freeContinue = false

def Operands (ctx : Context) (x : Node) : Prop :=
  ∀ d : Form, x = d.node → d.Good → Static ctx d → ∀ path,
    StatementAudit.Hoistable.operands ctx.realm ctx.opts (d.inner ctx.cfg) (0::path) d.parameters ∧
    Body ctx d path

theorem ready_script (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (operands : Operands ctx x) : Ready ctx x := by
  intro d eq good
  subst x
  have checks := static_script ok found query aligned
  refine ⟨checks,fun path => ?_⟩
  obtain ⟨more,program,body,lex,vars,brk,cont⟩ := operands d rfl good checks path
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  exact ⟨program,parameter_inputs ok found query mod good checks more,body,lex,vars,brk,cont⟩

theorem typed_script (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (operands : Operands ctx x) : Typed ctx x :=
  typed p m (ready_script ok found query aligned operands)

theorem empty_body (empty : ∃ ts ρ, d.code.children = [.production .FunctionStatementList ts ρ []]) :
    Body ctx d path := by
  obtain ⟨ts,ρ,h⟩ := empty
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,xs⟩,_⟩
  all_goals change xs = _ at h; subst xs
  all_goals exact ⟨{code := .empty},rfl,rfl,rfl,rfl,rfl⟩

/-- Empty block with possibly many identifier parameters, including
a trailing comma or a rest identifier. -/
def Plain (x : Node) : Prop :=
  ∃ d : Form, x = d.node ∧ d.parameters.contains .BindingPattern = false ∧
    d.parameters.contains .Initializer = false ∧
    ∃ ts ρ, d.code.children = [.production .FunctionStatementList ts ρ []]

def codeOf (x : Node) :=
  let body := x.children.reverse[1]?
  match body with
  | some (.production .FunctionBody _ _ ys) => ys
  | some (.production _ _ _ [.production .FunctionBody _ _ ys]) => ys
  | _ => []

private theorem positions (d : Form) :
    d.node.children.reverse[4]? = some d.parameters ∧ codeOf d.node = d.code.children := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> exact ⟨rfl,rfl⟩

theorem plain_operands (plain : Plain x) : Operands ctx x := by
  obtain ⟨d,rfl,patterns,initializers,empty⟩ := plain
  intro e eq _ _ path
  obtain ⟨params,block⟩ := positions d
  rw [eq,(positions e).1] at params
  rw [eq,(positions e).2] at block
  rw [←Option.some.inj params] at patterns initializers
  rw [←block] at empty
  exact ⟨StatementAudit.Hoistable.tree_operands initializers patterns,empty_body empty⟩

theorem plain_script (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (plain : Plain x) : Typed ctx x :=
  typed_script p m ok found query aligned (plain_operands plain)


/-- Empty-body definitions need no child translations when their
formal parameter lists are empty. This form works without an enclosing
Script, for instance at a generated grammar entry point. -/
theorem ready_empty (params : x.children.reverse[4]?.map Node.children = some [])
    (body : ∃ ts ρ, codeOf x = [.production .FunctionStatementList ts ρ []])
    (check : checkFunction ctx.cfg x = .ok ()) : Ready ctx x := by
  intro d eq _
  subst x
  obtain ⟨ps,block⟩ := positions d
  rw [ps,Option.map_some] at params
  rw [block] at body
  refine ⟨⟨check,?_,?_⟩,fun path => ?_⟩
  · obtain ⟨ts,ρ,h⟩ := body
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,xs⟩,_⟩
    all_goals change xs = _ at h; subst xs; rfl
  · obtain ⟨ts,ρ,h⟩ := body
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,xs⟩,_⟩
    all_goals change xs = _ at h; subst xs; rfl
  · obtain ⟨program,compiled,lex,vars,brk,cont⟩ := empty_body (ctx := ctx) (path := path) body
    refine ⟨program,?_,compiled,lex,vars,brk,cont⟩
    have h : d.params.children = [] := Option.some.inj params
    unfold Form.parameters Frame.node
    rw [h]
    trivial

end Ecma262.Runtime.ExpressionCoverage.Functions
