module

public import Ecma262.Runtime.DynamicCoverage.Shape
public import Ecma262.Runtime.DynamicEarlyAuditDecision
public import Ecma262.RegExp.Reader.Escape.Base
public import Ecma262.Runtime.GeneratorDefinitionAudit.Checks
public import Ecma262.Runtime.FunctionDefinitionAudit.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode DynamicAudit
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def operands (e : Node) : Option (Node × Node) :=
  match e.children.filter (·.symbol.isSome) with
  | [_,p,b] | [p,b] => some (p,b)
  | _ => none

/-- Compare every token (including leading trivia), lexical subtree,
production, parameter setting and restored span. No erasure of line
terminators or ASI information is performed. -/
def aligned (t : Trees) : Bool :=
  letI : DecidableEq Node := RegExp.Reader.Respell.sameNode
  decide (operands t.expr = some (t.params,t.body))

theorem aligned_iff (t : Trees) :
    aligned t = true ↔ operands t.expr = some (t.params,t.body) := by
  unfold aligned
  letI : DecidableEq Node := RegExp.Reader.Respell.sameNode
  exact decide_eq_true_iff

structure Restrictions (kind : DynamicKind) (p b : Node) : Prop where
  strict : hasUseStrictDirective b = true → GeneratorDefinition.simple p = true
  names : ∃ names lex, boundNames p = .ok names ∧ lexicallyDeclaredNames b = .ok lex ∧
    (GeneratorDefinition.requiresUniqueParameters (hasUseStrictDirective b) p = true → names.Nodup) ∧
    ∀ n ∈ names, n ∉ lex
  noYield : generator kind = true → containsNonterminal p .YieldExpression = false
  noAwait : asyncMode kind = true → containsNonterminal p .AwaitExpression = false
  noSuper : containsNonterminal p .SuperCall = false ∧ containsNonterminal b .SuperCall = false ∧
    containsNonterminal p .SuperProperty = false ∧ containsNonterminal b .SuperProperty = false

variable {k : DynamicKind} {params : List JSString} {text : JSString}
    {s : DynamicSource k params text} {f : Features} {p b e : Node}

private theorem outer (ok : DynamicAccepted f s p b e) :
    checkFunction (dynamicParseConfig f) e = .ok () := by
  have checks := ok.expressionValid
  have complete := ok.expressionParse.complete
  unfold checkTree checkTreeMode at checks
  simp only [Supplemental.normalize_complete complete,complete,ite_true,AnnexC.sequence_ok] at checks
  have checked := AnnexC.checked_at (path := []) (node := e) (strict := StrictMode.mode false e)
    checks.2.2 rfl rfl
  obtain ⟨_,_,_,rfl⟩ := DynamicCoverage.shape ok.expressionParse
  cases k <;> exact checked

private theorem parameters (params : checkParameters false false p b = .ok ())
    (form : SourceCode.simpleParameters p = GeneratorDefinition.simple p) :
    (hasUseStrictDirective b = true → GeneratorDefinition.simple p = true) ∧
    ∃ names lex, boundNames p = .ok names ∧ lexicallyDeclaredNames b = .ok lex ∧
    (GeneratorDefinition.requiresUniqueParameters (hasUseStrictDirective b) p = true → names.Nodup) ∧
    ∀ n ∈ names, n ∉ lex := by
  unfold checkParameters at params
  simp only [form,Bool.false_or] at params
  cases names : boundNames p with
  | error err =>
    simp only [names,Bind.bind,Except.bind] at params
    split at params <;> contradiction
  | ok xs =>
    cases lex : lexicallyDeclaredNames b with
    | error err =>
      simp only [names,lex,Bind.bind,Except.bind] at params
      repeat' split at params
      all_goals contradiction
    | ok ys =>
      have no : (hasUseStrictDirective b && !GeneratorDefinition.simple p) = false := by
        cases eq : (hasUseStrictDirective b && !GeneratorDefinition.simple p)
        · rfl
        · rw [eq] at params; contradiction
      refine ⟨by simpa using no,xs,ys,rfl,rfl,?_⟩
      by_cases nodup : xs.Nodup <;>
        cases unique : GeneratorDefinition.requiresUniqueParameters (hasUseStrictDirective b) p <;>
        simp [names,lex,Bind.bind,Except.bind,nodup,unique,pure,Except.pure,no] at params <;>
        simp [nodup] <;> exact params

private theorem ordinary {kind : FunctionDefinitionAudit.Kind}
    (form : FunctionDefinitionAudit.Form kind e)
    (gen : generator k = false) (async : asyncMode k = kind.async)
    (ok : checkFunction (dynamicParseConfig f) e = .ok ()) :
    ∃ p b, operands e = some (p,b) ∧ Restrictions k p b := by
  obtain ⟨d,rfl,_⟩ := form
  refine ⟨d.params,d.body,?_,?_⟩
  · rcases d with ⟨_,_,_,_,_|_,_,_,_,_,_,_⟩ <;> cases kind <;> rfl
  rw [FunctionDefinitionAudit.check_function] at ok
  unfold FunctionDefinitionAudit.Definition.early at ok
  cases name : d.nameOK (dynamicParseConfig f) <;> simp only [name,Bool.false_eq_true,ite_false,ite_true] at ok <;> try contradiction
  obtain ⟨check,rest⟩ := (AnnexC.sequence_ok _ _).mp ok
  obtain ⟨rule,names⟩ := parameters check rfl
  cases a : d.hasAwait <;> cases s : d.hasSuper <;> rw [a,s] at rest <;> try contradiction
  have no : kind.async = true → containsNonterminal d.params .AwaitExpression = false := by
    simp [FunctionDefinitionAudit.Definition.hasAwait] at a
    exact a
  simp only [FunctionDefinitionAudit.Definition.hasSuper,List.any_cons,List.any_nil,
    Bool.or_eq_false_iff] at s
  exact ⟨rule,names,by simp [gen],by rw [async]; exact no,by exact ⟨s.1.2,s.2.1.2,s.1.1,s.2.1.1⟩⟩

private theorem generated {kind : GeneratorDefinitionAudit.Kind}
    (form : GeneratorDefinitionAudit.Shape kind e)
    (async : asyncMode k = kind.asynchronous)
    (ok : checkFunction (dynamicParseConfig f) e = .ok ()) :
    ∃ p b, operands e = some (p,b) ∧ Restrictions k p b := by
  obtain ⟨d,layout⟩ := form.layout
  refine ⟨d.params,d.body,?_,?_⟩
  · unfold operands
    rw [layout.nodes]
    cases d.binding <;> rfl
  unfold checkFunction at ok
  simp only [layout.tag.1,ite_true] at ok
  change (do unless ← validGenerator false e do throw .syntaxError; return () : ModuleResult Unit) = _ at ok
  have valid : validGenerator false e = .ok true := by
    cases eq : validGenerator false e with
    | error err => rw [eq] at ok; contradiction
    | ok v => rw [eq] at ok; cases v <;> first | contradiction | rfl
  obtain ⟨strict,_,names,⟨yield,await,refs⟩,_⟩ := (layout.accepts false).mp valid
  exact ⟨strict,names,fun _ => yield,by rw [async]; exact await,refs⟩

/-- Apply the whole-expression rules to the expression's actual operands.
This direction needs no comparison with the two standalone parses. -/
theorem composed (ok : DynamicAccepted f s p b e) :
    ∃ a c, operands e = some (a,c) ∧ Restrictions k a c := by
  have check := outer ok
  cases k with
  | normal => exact ordinary (FunctionDefinitionAudit.fromText (k := .expression)
      ok.expressionParse) rfl rfl check
  | asynchronous => exact ordinary (FunctionDefinitionAudit.fromText (k := .asyncExpression)
      ok.expressionParse) rfl rfl check
  | generator => exact generated (GeneratorDefinitionAudit.fromText ⟨false,false⟩
      ok.expressionParse) rfl check
  | asyncGenerator => exact generated (GeneratorDefinitionAudit.fromText ⟨true,false⟩
      ok.expressionParse) rfl check

theorem operands_children (parts : operands e = some (p,b)) :
    p ∈ e.children ∧ b ∈ e.children := by
  suffices both : p ∈ e.children.filter (·.symbol.isSome) ∧
      b ∈ e.children.filter (·.symbol.isSome) from
    ⟨(List.mem_filter.mp both.1).1,(List.mem_filter.mp both.2).1⟩
  unfold operands at parts
  split at parts
  · rename_i eq
    cases parts
    rw [eq]
    simp
  · rename_i eq
    cases parts
    rw [eq]
    simp
  · contradiction

/-- Strictness is transmitted by the expression's own production. The
operand identity transfers this fact to the two stored fragments. -/
theorem parameter_site (ok : DynamicAccepted f s p b e)
    (parts : operands e = some (p,b)) : AnnexC.ParameterSite p b e := by
  obtain ⟨pm,bm⟩ := operands_children parts
  refine ⟨pm,?_⟩
  intro directive
  have tag {c : Config} {nt : NT} {n : Node} {args : List Argument} {src : Source}
      (d : ASI.RefinedText c nt args src n) : n.symbol = some nt := by
    obtain ⟨_,_,_,rfl⟩ := DynamicCoverage.shape d
    rfl
  have body : e.children.any (fun n => n.symbol.any StrictMode.isBody && hasUseStrictDirective n) = true := by
    refine List.any_eq_true.mpr ⟨b,bm,Bool.and_eq_true_iff.mpr ⟨?_,directive⟩⟩
    rw [tag ok.bodyParse]
    cases k <;> rfl
  unfold StrictMode.entersStrictFunction
  rw [tag ok.expressionParse,tag ok.parameterParse]
  simp only [body,Bool.and_true]
  cases k <;> rfl

end Ecma262.Runtime.DynamicEarlyAudit
