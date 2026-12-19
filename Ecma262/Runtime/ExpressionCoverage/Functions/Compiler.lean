module

public import Ecma262.Runtime.ExpressionCoverage.Functions.Static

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

variable {d : Form} {program : ScriptBody} {ps : List Parameter}

def Form.bodyTail (d : Form) (cfg : Config) :=
  if d.generator then false else Tail.functionRoot (d.inner cfg).strict d.body

structure Inputs (ctx : Context) (path : List Nat) (d : Form) (program : ScriptBody) : Prop where
  params : ParameterAudit.inputs ctx.realm ctx.opts (d.inner ctx.cfg) (0::path) d.parameters
  body : LoopAudit.compile ctx.realm ctx.opts d.body (1::path) (d.inner ctx.cfg)
    (d.bodyTail ctx.cfg) = .ok (.body program)
  lexical : lexicallyDeclaredNames d.body = .ok (program.lexical.map LexicalName.name)
  vars : varDeclaredNames d.body = .ok (program.variables.flatMap IR.VarDecl.names)
  brk : program.freeBreak = false
  cont : program.freeContinue = false

def Form.ordinary (d : Form) : FunctionDefinitionAudit.Definition
    (if d.async then .asyncExpression else .expression) :=
  ⟨d.span,d.env,d.start,d.keyword,d.binding,d.left,d.params,d.right,d.openBrace,d.bodyFrame,d.closeBrace⟩
def Form.parts (d : Form) : GeneratorDefinitionAudit.Parts := ⟨d.name,d.parameters,d.body⟩
def Form.gkind (d : Form) : GeneratorDefinitionAudit.Kind := ⟨d.async,false⟩
def Form.output (d : Form) (cfg : Config) (path : List Nat) : Syntax.Expr :=
  if d.generator then GeneratorDefinitionAudit.expression
    (d.parts.syntaxTree d.gkind cfg d.node path) d.parts.name
  else functionExpression (d.ordinary.tree cfg path) d.parts.name

private theorem ordinary_case {kind : FunctionDefinitionAudit.Kind}
    {f : FunctionDefinitionAudit.Definition kind} {name : Option JSString}
    (check : checkFunction cfg f.node = .ok ())
    (binding : f.binding cfg = .ok name)
    (params : ParameterAudit.Compiled r opts (f.inner cfg) (0::path) .FormalParameters f.formals ps)
    (body : f.bodyTranslation r opts cfg path = .ok (.body program))
    (lex : lexicallyDeclaredNames f.body = .ok (program.lexical.map LexicalName.name))
    (labels : validLabelsFor (f.inner cfg) f.body = true)
    (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) (tail : Bool) :
    LoopAudit.compile r opts f.node path cfg tail = .ok (f.result cfg path name) := by
  rw [LoopAudit.compile,FunctionDefinitionAudit.compile,binding]
  change f.piece r opts cfg path name = _
  erw [FunctionDefinitionAudit.piece_eq,params.program,body,
    FunctionDefinitionAudit.validation _ _ labels brk cont valid]
  rw [FunctionDefinitionAudit.at_definition (FunctionDefinitionAudit.name_valid binding)
    params.toMetadata lex] at check
  split at check
  · contradiction
  · rw [ite_eq_right (by assumption)]

theorem Form.layout (g : d.generator = true) :
    GeneratorDefinitionAudit.Layout d.gkind d.node d.parts := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;>
    first | contradiction | exact .named rfl rfl rfl rfl | exact .unnamed rfl rfl rfl (by intro h; contradiction)

theorem accepts (g : d.generator = true) (checks : Static ctx d) :
    GeneratorDefinitionAudit.Accepts d.gkind d.parts ctx.cfg.strict := by
  have checked := checks.checked
  have gen : GeneratorDefinition.isGenerator d.node = true := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | rfl
  unfold checkFunction at checked
  rw [gen] at checked
  apply ((Form.layout g).accepts _).mp
  cases v : validGenerator ctx.cfg.strict d.node with
  | error => rw [v] at checked; contradiction
  | ok flag => cases flag <;> first | rfl | rw [v] at checked; contradiction

private theorem generator_case (g : d.generator = true)
    (input : Valid ctx d.node) (checks : Static ctx d)
    (params : ParameterAudit.Compiled ctx.realm ctx.opts (d.inner ctx.cfg) (0::path)
      .FormalParameters d.params ps)
    (body : LoopAudit.compile ctx.realm ctx.opts d.body (1::path) (d.inner ctx.cfg) false =
      .ok (.body program))
    (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) (tail : Bool) :
    LoopAudit.compile ctx.realm ctx.opts d.node path ctx.cfg tail = .ok (.expr (d.output ctx.cfg path)) := by
  have layout := Form.layout g
  have passes := accepts g checks
  have unique : ParameterAudit.uniqueAt (d.inner ctx.cfg).strict .FormalParameters d.params = true →
      (parameterNames ps).Nodup := by
    obtain ⟨names,_,bound,_,unique,_⟩ := passes.2.2.1
    rw [Except.ok.inj (params.bound.symm.trans bound)]
    rw [Bool.or_comm] at unique
    exact unique
  have child : GeneratorDefinitionAudit.Child ctx.realm ctx.opts ctx.cfg path d.parts ps program :=
    ⟨params.accepted.mpr unique,body⟩
  have ok := (layout.compilable ctx.cfg program).mpr
    ⟨passes,checks.labels,brk,cont,valid,by
      intro id eq
      change d.name = some id at eq
      unfold Form.name at eq
      obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨allow,name,dec⟩ := name_checks input found
      refine ⟨allow,?_⟩
      simp [GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name,found,dec]⟩
  rw [LoopAudit.compile,layout.compile child,ok,Form.output,g]
  rfl

private theorem binding (input : Valid ctx d.node) (g : d.generator = false) :
    d.ordinary.binding ctx.cfg = .ok d.parts.name := by
  cases id : d.binding with
  | none =>
    simp only [Form.ordinary,FunctionDefinitionAudit.Definition.binding,id,
      GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name]
    rfl
  | some f =>
    obtain ⟨valid,name,read⟩ := name_checks input id
    have ok : d.ordinary.nameOK ctx.cfg = true := by
      unfold FunctionDefinitionAudit.Definition.nameOK
      rw [show d.ordinary.id = some f from id]
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | exact valid
    rw [FunctionDefinitionAudit.binding_value (f := f) id ok,read]
    simp only [GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name,id,Option.map_some,Option.bind_some,read]

theorem compile (good : d.Good) (input : Valid ctx d.node) (checks : Static ctx d)
    (inputs : Inputs ctx path d program) (tail : Bool) :
    LoopAudit.compile ctx.realm ctx.opts d.node path ctx.cfg tail = .ok (.expr (d.output ctx.cfg path)) := by
  obtain ⟨ps,params⟩ := good.1.compiles inputs.params
  have valid := (FunctionDefinitionAudit.body_names inputs.lexical inputs.vars).mp checks.scope
  have body := inputs.body
  unfold Form.bodyTail at body
  cases g : d.generator with
  | true =>
    rw [g] at body
    exact generator_case g input checks params body inputs.brk inputs.cont valid tail
  | false =>
    rw [g] at body
    have bind := binding input g
    have chk := checks.checked
    have lex := inputs.lexical
    have labels := checks.labels
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩
    all_goals first | contradiction | exact ordinary_case chk bind params body lex labels inputs.brk inputs.cont valid tail

end Ecma262.Runtime.ExpressionCoverage.Functions
