module

public import Ecma262.Runtime.ModuleCoverage.Functions.Grammar
public import Ecma262.Runtime.ExpressionCoverage.Functions.Module.Static
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Module.Parameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Functions
open Grammar SourceCode ScriptSyntax ExpressionCoverage ParameterAudit AnnexC
open ExpressionCoverage.Functions (Form Inputs)
open LegacyAudit (Pass)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {r : Realm} {opts : Options} {path : List Nat} {cfg : Config}
  {n : Node} {src : Source} {d : Form} {program : ScriptBody} {ps : List Parameter}

def ordinary (d : Form) : FunctionDefinitionAudit.Definition
    (if d.async then .asyncDeclaration else .declaration) :=
  ⟨d.span,d.env,d.start,d.keyword,d.binding,d.left,d.params,d.right,d.openBrace,d.bodyFrame,d.closeBrace⟩

def gkind (d : Form) : GeneratorDefinitionAudit.Kind := ⟨d.async,true⟩

def output (d : Form) (cfg : Config) (path : List Nat) : ScriptBody :=
  if d.generator then GeneratorDefinitionAudit.declaration
    (d.parts.syntaxTree (gkind d) cfg (decl d) path) d.parts.name
  else FunctionDefinitionAudit.declare ((ordinary d).tree cfg path) d.parts.name
    (!d.async && !cfg.strict && cfg.annexB)

theorem fields (d : Form) (cfg : Config) (path : List Nat) :
    let p := output d cfg path
    Good p ∧ p.lexical = [] ∧
      ∃ create, p.variables = [.function (d.parts.name.getD syntheticDefault) create] := by
  unfold output
  cases d.generator <;> exact ⟨⟨rfl,rfl⟩,rfl,_,rfl⟩

structure Checks (ctx : Context) (d : Form) : Prop where
  layout : LayoutOK d
  checked : checkFunction ctx.cfg (decl d) = .ok ()
  scope : checkScope d.body = .ok ()
  labels : validLabelsFor (d.inner ctx.cfg) d.body = true
  name : ∀ f, d.binding = some f →
    validIdentifier (d.inner ctx.cfg).strict ctx.cfg.moduleGoal (f.node .BindingIdentifier) = true ∧
      ∃ name, identifierStringValue (f.node .BindingIdentifier) = some name


theorem checks (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (decl d)) (layout : LayoutOK d) :
    Checks (Expressions.context r opts) d := by
  have outside := ModuleStatic.outside ok found
  have body : occurrence (decl d) d.bodyPath = some d.block :=
    (ExpressionCoverage.Functions.body_pos d false false).1
  obtain ⟨labels,scope⟩ := ModuleStatic.statements ok (occurrence_append found body) rfl
  refine ⟨layout,?_,(Ecma262.Runtime.ExpressionCoverage.Functions.body_scope d).trans scope,?_,?_⟩
  · rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> exact outside
  · rw [Ecma262.Runtime.ExpressionCoverage.Functions.body_labels,Form.inner_of_strict d rfl]; exact labels
  · intro f bind
    have id : occurrence (decl d) [d.index] = some (f.node .BindingIdentifier) := by
      rcases d with ⟨_|_,_|_,_,_,_,_,_,b,_,_,_,_,_,_,_,_⟩
      all_goals change b = _ at bind; subst b; rfl
    rw [Form.inner_of_strict d rfl]
    exact bindingChecks (module_at ok (occurrence_append found id)).primary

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


theorem generator_layout (g : d.generator = true) (ok : LayoutOK d) :
    GeneratorDefinitionAudit.Layout (gkind d) (decl d) d.parts := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;>
    first | contradiction | exact .named rfl rfl rfl rfl
          | exact .unnamed rfl rfl rfl (fun _ => ok.unnamed rfl)

theorem accepts (g : d.generator = true) (checks : Checks ctx d) :
    GeneratorDefinitionAudit.Accepts (gkind d) d.parts ctx.cfg.strict := by
  have checked := checks.checked
  have gen : GeneratorDefinition.isGenerator (decl d) = true := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | rfl
  unfold checkFunction at checked
  rw [gen] at checked
  apply ((generator_layout g checks.layout).accepts _).mp
  cases v : validGenerator ctx.cfg.strict (decl d) with
  | error => rw [v] at checked; contradiction
  | ok flag => cases flag <;> first | rfl | rw [v] at checked; contradiction

private theorem generator_case (g : d.generator = true)
    (checks : Checks ctx d)
    (params : ParameterAudit.Compiled ctx.realm ctx.opts (d.inner ctx.cfg) (0::path)
      .FormalParameters d.params ps)
    (body : LoopAudit.compile ctx.realm ctx.opts d.body (1::path) (d.inner ctx.cfg) false =
      .ok (.body program))
    (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) (tail : Bool) :
    LoopAudit.compile ctx.realm ctx.opts (decl d) path ctx.cfg tail = .ok (.body (output d ctx.cfg path)) := by
  have layout := generator_layout g checks.layout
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
      obtain ⟨allow,name,dec⟩ := checks.name _ found
      refine ⟨allow,?_⟩
      simp [GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name,found,dec]⟩
  rw [LoopAudit.compile,layout.compile child,ok,output,g]
  rfl

private theorem binding (checks : Checks ctx d) (g : d.generator = false) :
    (ordinary d).binding ctx.cfg = .ok d.parts.name := by
  cases id : d.binding with
  | none =>
    simp only [ordinary,FunctionDefinitionAudit.Definition.binding,id,
      GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name]
    rfl
  | some f =>
    obtain ⟨valid,name,read⟩ := checks.name _ id
    have ok : (ordinary d).nameOK ctx.cfg = true := by
      unfold FunctionDefinitionAudit.Definition.nameOK
      rw [show (ordinary d).id = some f from id]
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | exact valid
    rw [FunctionDefinitionAudit.binding_value (f := f) id ok,read]
    simp only [GeneratorDefinitionAudit.Parts.name,Form.parts,Form.name,id,Option.map_some,Option.bind_some,read]

theorem compile (checks : Checks ctx d)
    (inputs : Inputs ctx path d program) (tail : Bool) :
    LoopAudit.compile ctx.realm ctx.opts (decl d) path ctx.cfg tail = .ok (.body (output d ctx.cfg path)) := by
  obtain ⟨ps,params⟩ := checks.layout.params.compiles inputs.params
  have valid := (FunctionDefinitionAudit.body_names inputs.lexical inputs.vars).mp checks.scope
  have body := inputs.body
  unfold Form.bodyTail at body
  cases g : d.generator with
  | true =>
    rw [g] at body
    exact generator_case g checks params body inputs.brk inputs.cont valid tail
  | false =>
    rw [g] at body
    have bind := binding checks g
    have chk := checks.checked
    have lex := inputs.lexical
    have labels := checks.labels
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩
    all_goals first | contradiction | exact ordinary_case chk bind params body lex labels inputs.brk inputs.cont valid tail

theorem parameter_names (checked : Checks ctx d) : Pass (boundNames d.parameters) := by
  cases g : d.generator with
  | true =>
    obtain ⟨names,_,bound,_⟩ := (accepts g checked).2.2.1
    exact ⟨names,bound⟩
  | false =>
    have fn := checked.checked
    have rule : checkFunction ctx.cfg (ordinary d).node = .ok () := by
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | exact fn
    exact Ecma262.Runtime.StatementAudit.Hoistable.ordinary_names rule


end Ecma262.Runtime.ModuleCoverage.Functions
