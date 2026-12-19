module

public import Ecma262.Runtime.StatementAudit.Hoistable.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ScriptSyntax SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {d : Form} {n x : Node} {r : Realm} {opts : Options} {path : List Nat}
  {cfg : Config} {name : JSString} {program : ScriptBody} {ps : List Parameter}

def Form.bodyTail (d : Form) (cfg : Config) :=
  if d.generator then false else Tail.functionRoot (d.inner cfg).strict d.body

/-- Only child translations remain. The parameter compiler handles all
list forms and duplicate checks from its separate operand translations.
For the body, its compiled declarations agree with its static scopes and
its flags record the absence of free unlabelled jumps. -/
structure Inputs (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (d : Form) (program : ScriptBody) : Prop where
  params : ParameterAudit.inputs r opts (d.inner cfg) (0::path) d.parameters
  body : LoopAudit.compile r opts d.body (1::path) (d.inner cfg) (d.bodyTail cfg) = .ok (.body program)
  lexical : lexicallyDeclaredNames d.body = .ok (program.lexical.map LexicalName.name)
  vars : varDeclaredNames d.body = .ok (program.variables.flatMap IR.VarDecl.names)
  brk : program.freeBreak = false
  cont : program.freeContinue = false

def Form.ordinary (d : Form) : FunctionDefinitionAudit.Definition
    (if d.async then .asyncDeclaration else .declaration) :=
  ⟨d.span,d.env,d.start,d.keyword,some d.binding,d.left,d.params,d.right,d.openBrace,d.bodyFrame,d.closeBrace⟩

def Form.parts (d : Form) : GeneratorDefinitionAudit.Parts := ⟨some d.name,d.parameters,d.body⟩
def Form.gkind (d : Form) : GeneratorDefinitionAudit.Kind := ⟨d.async,true⟩

def Form.output (d : Form) (cfg : Config) (path : List Nat) (name : JSString) : ScriptBody :=
  if d.generator then GeneratorDefinitionAudit.declaration
    (d.parts.syntaxTree d.gkind cfg d.node path) (some name)
  else FunctionDefinitionAudit.declare (d.ordinary.tree cfg path) (some name)
    (!d.async && !cfg.strict && cfg.annexB)

theorem Form.output_fields (d : Form) (cfg : Config) (path : List Nat) (name : JSString) :
    let p := d.output cfg path name
    p.lexical = [] ∧ (∃ create, p.variables = [.function name create]) ∧
      p.freeBreak = false ∧ p.freeContinue = false ∧ p.usingDecl = false := by
  unfold output; cases d.generator <;> exact ⟨rfl,⟨_,rfl⟩,rfl,rfl,rfl⟩

private theorem ordinary_case {kind : FunctionDefinitionAudit.Kind}
    {f : FunctionDefinitionAudit.Definition kind}
    (check : checkFunction cfg f.node = .ok ())
    (binding : f.binding cfg = .ok (some name))
    (params : ParameterAudit.Compiled r opts (f.inner cfg) (0::path) .FormalParameters f.formals ps)
    (body : f.bodyTranslation r opts cfg path = .ok (.body program))
    (lex : lexicallyDeclaredNames f.body = .ok (program.lexical.map LexicalName.name))
    (labels : validLabelsFor (f.inner cfg) f.body = true)
    (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) (tail : Bool) :
    LoopAudit.compile r opts f.node path cfg tail = .ok (f.result cfg path (some name)) := by
  rw [LoopAudit.compile,FunctionDefinitionAudit.compile,binding]
  change f.piece r opts cfg path (some name) = _
  erw [FunctionDefinitionAudit.piece_eq,params.program,body,
    FunctionDefinitionAudit.validation _ _ labels brk cont valid]
  rw [FunctionDefinitionAudit.at_definition (FunctionDefinitionAudit.name_valid binding)
    params.toMetadata lex] at check
  split at check
  · contradiction
  · rw [ite_eq_right (by assumption)]

private theorem generator_case (g : d.generator = true)
    (checks : Static cfg d name)
    (params : ParameterAudit.Compiled r opts (d.inner cfg) (0::path) .FormalParameters d.params ps)
    (body : LoopAudit.compile r opts d.body (1::path) (d.inner cfg) false = .ok (.body program))
    (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) (tail : Bool) :
    LoopAudit.compile r opts d.node path cfg tail = .ok (.body (d.output cfg path name)) := by
  have layout : GeneratorDefinitionAudit.Layout d.gkind d.node d.parts := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;>
      first | contradiction | exact .named rfl rfl rfl rfl
  have checked := checks.checked
  have gen : GeneratorDefinition.isGenerator d.node = true := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | rfl
  unfold checkFunction at checked
  rw [gen] at checked
  have passes : validGenerator cfg.strict d.node = .ok true := by
    cases v : validGenerator cfg.strict d.node with
    | error => rw [v] at checked; contradiction
    | ok flag => cases flag <;> first | rfl | rw [v] at checked; contradiction
  have accepts := (layout.accepts cfg.strict).mp passes
  have unique : ParameterAudit.uniqueAt (d.inner cfg).strict .FormalParameters d.params = true →
      (parameterNames ps).Nodup := by
    obtain ⟨names,_,bound,_,unique,_⟩ := accepts.2.2.1
    rw [Except.ok.inj (params.bound.symm.trans bound)]
    rw [Bool.or_comm] at unique
    exact unique
  have child : GeneratorDefinitionAudit.Child r opts cfg path d.parts ps program :=
    ⟨params.accepted.mpr unique,body⟩
  have dec : d.parts.name = some name := checks.decode
  have ok := (layout.compilable cfg program).mpr
    ⟨accepts,checks.labels,brk,cont,valid,by
      intro id eq
      change some d.name = some id at eq
      cases eq
      exact ⟨checks.valid,by rw [dec];rfl⟩⟩
  rw [LoopAudit.compile,layout.compile child,ok,dec,Form.output,g]
  rfl

theorem compile (good : d.Good) (checks : Static cfg d name)
    (inputs : Inputs r opts cfg path d program) (tail : Bool) :
    LoopAudit.compile r opts d.node path cfg tail = .ok (.body (d.output cfg path name)) := by
  obtain ⟨ps,params⟩ := good.1.compiles inputs.params
  have valid := (FunctionDefinitionAudit.body_names inputs.lexical inputs.vars).mp checks.scope
  have body := inputs.body
  unfold Form.bodyTail at body
  cases g : d.generator with
  | true =>
    rw [g] at body
    exact generator_case g checks params body inputs.brk inputs.cont valid tail
  | false =>
    rw [g] at body
    have bind : d.ordinary.binding cfg = .ok (some name) := by
      have nameOk : d.ordinary.nameOK cfg = true := by
        have h := checks.valid
        rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | exact h
      rw [FunctionDefinitionAudit.binding_value (f := d.binding) rfl nameOk]
      have dec : identifierStringValue (d.binding.node .BindingIdentifier) = some name := checks.decode
      rw [dec]
    have chk := checks.checked
    have lex := inputs.lexical
    have labels := checks.labels
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    all_goals first | contradiction | exact ordinary_case chk bind params body lex labels inputs.brk inputs.cont valid tail

end Ecma262.Runtime.StatementAudit.Hoistable
