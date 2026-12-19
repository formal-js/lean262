module

public import Ecma262.Runtime.FunctionDefinitionAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ScriptSyntax
open ParameterAudit (Frame Metadata)

variable {k : Kind} {d : Definition k} {cfg : Config} {ps : List Parameter} {program : ScriptBody}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def Definition.nameOK (d : Definition k) (cfg : Config) : Bool :=
  d.id.all fun id => validIdentifier (d.inner cfg).strict cfg.moduleGoal (id.node .BindingIdentifier)

def Definition.hasSuper (d : Definition k) : Bool :=
  [d.params,d.body].any (fun n => containsNonterminal n .SuperProperty || containsNonterminal n .SuperCall)

def Definition.hasAwait (d : Definition k) := k.async && containsNonterminal d.params .AwaitExpression

def Definition.early (d : Definition k) (cfg : Config) : ModuleResult Unit := do
  unless d.nameOK cfg do throw .syntaxError
  SourceCode.checkParameters cfg.strict false d.params d.body
  if d.hasAwait then throw .syntaxError
  if d.hasSuper then throw .syntaxError

theorem name_valid (binding : d.binding cfg = .ok name) : d.nameOK cfg = true := by
  unfold Definition.binding at binding
  unfold Definition.nameOK
  cases h : d.id with
  | none => rfl
  | some id =>
    rw [h] at binding
    dsimp only at binding
    change validIdentifier _ _ (id.node .BindingIdentifier) = true
    cases v : validIdentifier (d.inner cfg).strict cfg.moduleGoal (id.node .BindingIdentifier)
    · rw [v] at binding; contradiction
    · rfl

theorem reject_invalid (bad : d.nameOK cfg = false) : d.binding cfg = .error .syntaxError := by
  unfold Definition.binding
  unfold Definition.nameOK at bad
  cases h : d.id with
  | none => rw [h] at bad; contradiction
  | some id =>
    rw [h] at bad
    change validIdentifier _ _ (id.node .BindingIdentifier) = false at bad
    dsimp only
    rw [bad]
    rfl

/-- A well-spelled name can exceed the implementation's String domain.
The compiler distinguishes that failure from an invalid identifier. -/
theorem binding_value (id : d.id = some f) (good : d.nameOK cfg = true) :
    d.binding cfg = match identifierStringValue (f.node .BindingIdentifier) with
      | some s => .ok (some s)
      | none => .error .stringLimit := by
  unfold Definition.nameOK at good
  rw [id] at good
  change validIdentifier (d.inner cfg).strict cfg.moduleGoal (f.node .BindingIdentifier) = true at good
  unfold Definition.binding
  rw [id]
  dsimp only
  rw [good]
  cases identifierStringValue (f.node .BindingIdentifier) <;> rfl

theorem overflow (id : d.id = some f) (good : d.nameOK cfg = true)
    (missing : identifierStringValue (f.node .BindingIdentifier) = none)
    (ready : runtimeCoversReady d.node = true) :
    translateBody r cfg opts d.node path = .error .stringLimit := by
  rw [translate ready,binding_value id good,missing]
  rfl

theorem async_body_mode (d : Definition k) (strict : Bool) :
    Tail.functionRoot strict d.body = (strict && !k.async) := by
  cases k <;> cases strict <;> rfl

theorem check_function (d : Definition k) (cfg : Config) :
    SourceCode.checkFunction cfg d.node = d.early cfg := by
  rcases d with ⟨_,_,_,_,_|_,_,_,_,_,_,_⟩ <;> cases k <;> rfl

theorem named_bound (decl : k.decl = true) (id : d.id = some f) :
    boundNames d.node = boundNames (f.node .BindingIdentifier) := by
  rcases d with ⟨_,_,_,_,_|x,_,_,_,_,_,_⟩
  · contradiction
  cases id
  cases k <;> first | contradiction | rfl

/-- The declaration's synthesized binding agrees with the name sent
to the function factory, including escaped identifiers. The span
premise follows from Derivation.forest_span on the identifier subtree. -/
theorem named_binding (decl : k.decl = true) (id : d.id = some f)
    (good : d.nameOK cfg = true) (spans : f.children.flatMap Node.span = f.span)
    (bound : boundNames d.node = .ok [s]) :
    d.binding cfg = .ok (some s) := by
  rw [named_bound decl id] at bound
  have same : identifierStringValue (f.node .BindingIdentifier) = some s :=
    DeclarationAudit.id_same spans bound
  rw [binding_value id good,same]

theorem default_bound (valid : Valid d) (decl : k.decl = true) (absent : d.id = none) :
    boundNames d.node = .ok [syntheticDefault] := by
  have default := valid.defaultOnly decl absent
  rcases d with ⟨_,ρ,_,_,_|b,_,_,_,_,_,_⟩
  case some => contradiction
  change ρ .Default = true at default
  cases k <;> try contradiction
  all_goals
    change (show ModuleResult (List JSString) from do
      unless ρ .Default && true do return ← ModuleNames.invalid _
      return [syntheticDefault]) = _
    rw [default]
    rfl

theorem body_names (locals : lexicallyDeclaredNames tree = .ok (program.lexical.map LexicalName.name))
    (vars : varDeclaredNames tree = .ok (program.variables.flatMap IR.VarDecl.names)) :
    SourceCode.checkScope tree = .ok () ↔ program.namesValid = true := by
  unfold SourceCode.checkScope ScriptBody.namesValid
  rw [locals,vars]
  simp only [Bind.bind,Except.bind]
  cases decide (program.lexical.map LexicalName.name).Nodup <;>
    cases (program.lexical.map LexicalName.name).any (program.variables.flatMap IR.VarDecl.names).contains <;>
      first | exact iff_of_true rfl rfl | exact iff_of_false (by intro h; cases h) (by intro h; cases h)

theorem check_ordinary (d : Definition k) (ps : List Parameter) (program : ScriptBody) :
    d.check ps program = true ↔
      (hasUseStrictDirective d.body = true → simpleParameters ps = true) ∧
      program.freeBreak = false ∧ program.freeContinue = false ∧ program.namesValid = true ∧
      (parameterNames ps).any (program.lexical.map LexicalName.name).contains = false ∧
      d.hasSuper = false := by
  cases h : hasUseStrictDirective d.body <;>
    simp [h,Definition.check,checkOrdinaryFunction,scriptIsStrict,Definition.hasSuper,
    containsOutsideFunction,and_assoc,and_comm,and_left_comm]

end Ecma262.Runtime.FunctionDefinitionAudit
