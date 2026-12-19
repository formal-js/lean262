module

public import Ecma262.Runtime.FunctionDefinitionAudit.Static

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ScriptSyntax
open ParameterAudit (Frame Metadata Compiled)

variable {k : Kind} {d : Definition k} {r : Realm} {opts : Options} {cfg : Config}
  {path : List Nat} {name : Option JSString} {ps : List Parameter} {program : ScriptBody}
set_option maxHeartbeats 1200000

def Definition.duplicates (d : Definition k) (cfg : Config) (ps : List Parameter) :=
  GeneratorDefinition.requiresUniqueParameters (d.inner cfg).strict d.params &&
    !decide (parameterNames ps).Nodup

def Definition.conflict (d : Definition k) (cfg : Config) (ps : List Parameter)
    (program : ScriptBody) :=
  (hasUseStrictDirective d.body && !simpleParameters ps) || d.duplicates cfg ps ||
    (parameterNames ps).any (program.lexical.map LexicalName.name).contains ||
    d.hasAwait || d.hasSuper

theorem at_definition (valid : d.nameOK cfg = true)
    (facts : Metadata .FormalParameters d.formals ps)
    (locals : lexicallyDeclaredNames d.body = .ok (program.lexical.map LexicalName.name)) :
    SourceCode.checkFunction cfg d.node =
      if d.conflict cfg ps program then .error .syntaxError else .ok () := by
  rw [check_function]
  unfold Definition.early
  rw [valid]
  change (show ModuleResult Unit from do
    SourceCode.checkParameters cfg.strict false (d.formals.node .FormalParameters) d.body
    if d.hasAwait then throw .syntaxError
    if d.hasSuper then throw .syntaxError) = _
  rw [facts.definition cfg.strict false locals]
  simp only [Bool.false_or,Definition.conflict,Definition.duplicates,Definition.inner,Definition.params,
    Bool.or_comm (hasUseStrictDirective d.body) cfg.strict]
  by_cases a : (hasUseStrictDirective d.body && !simpleParameters ps) = true <;>
    by_cases b : (GeneratorDefinition.requiresUniqueParameters (cfg.strict || hasUseStrictDirective d.body)
      (d.formals.node .FormalParameters) && !decide (parameterNames ps).Nodup) = true <;>
    by_cases l : (parameterNames ps).any (program.lexical.map LexicalName.name).contains = true <;>
    simp only [Bool.or_eq_true,a,b,l,true_or,or_true,ite_true,
      Bind.bind,Except.bind] <;> first | rfl | cases d.hasAwait <;> cases d.hasSuper <;> rfl

theorem check_eq (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) :
    d.check ps program = (!(hasUseStrictDirective d.body && !simpleParameters ps) &&
      !(parameterNames ps).any (program.lexical.map LexicalName.name).contains && !d.hasSuper) := by
  unfold Definition.check checkOrdinaryFunction Definition.hasSuper
  simp only [scriptIsStrict,containsOutsideFunction,brk,cont,valid,Bool.not_false,Bool.and_true]
  simp [List.any_cons,Bool.or_comm,Bool.or_assoc]

theorem validation (name : Option JSString) (path : List Nat)
    (labels : validLabelsFor (d.inner cfg) d.body = true)
    (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) :
    d.validate cfg path name
      (ParameterAudit.checked (ParameterAudit.uniqueAt (d.inner cfg).strict .FormalParameters d.formals) ps)
      (.ok (.body program)) =
      if d.conflict cfg ps program then .error .syntaxError else .ok (d.result cfg path name) := by
  have dup : ParameterAudit.checked
      (ParameterAudit.uniqueAt (d.inner cfg).strict .FormalParameters d.formals) ps =
      if d.duplicates cfg ps then .error .syntaxError else .ok (.params ps) := rfl
  rw [dup]
  unfold Definition.validate
  rw [labels]
  unfold Definition.conflict Definition.hasAwait
  cases (k.async && containsNonterminal d.params .AwaitExpression)
  · cases d.duplicates cfg ps
    · change (if d.check ps program = true then Except.ok (d.result cfg path name)
                else .error Syntax.Gap.syntaxError) = _
      rw [check_eq brk cont valid]
      cases (hasUseStrictDirective d.body && !simpleParameters ps) <;>
        cases (parameterNames ps).any (program.lexical.map LexicalName.name).contains <;>
        cases d.hasSuper <;> rfl
    · simp; rfl
  · simp; rfl

/-- The definition's early errors and the actual translator agree once
the separate code checks and the name conversion have succeeded.
Parameter duplicates are deliberately still allowed in the premises. -/
theorem agreement (ready : runtimeCoversReady d.node = true)
    (binding : d.binding cfg = .ok name)
    (params : Compiled r opts (d.inner cfg) (0::path) .FormalParameters d.formals ps)
    (body : d.bodyTranslation r opts cfg path = .ok (.body program))
    (locals : lexicallyDeclaredNames d.body = .ok (program.lexical.map LexicalName.name))
    (labels : validLabelsFor (d.inner cfg) d.body = true)
    (brk : program.freeBreak = false) (cont : program.freeContinue = false)
    (valid : program.namesValid = true) :
    translateBody r cfg opts d.node path =
      match SourceCode.checkFunction cfg d.node with
      | .error _ => .error .syntaxError
      | .ok () => .ok (d.result cfg path name) := by
  rw [compilation ready binding params.program body,validation name path labels brk cont valid,
    at_definition (name_valid binding) params.toMetadata locals]
  split <;> rfl

theorem invalid_name (ready : runtimeCoversReady d.node = true)
    (bad : d.nameOK cfg = false) :
    translateBody r cfg opts d.node path = .error .syntaxError ∧
    SourceCode.checkFunction cfg d.node = .error .syntaxError := by
  rw [translate ready,reject_invalid bad,check_function,Definition.early,bad]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.FunctionDefinitionAudit
