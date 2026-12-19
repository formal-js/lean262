module

public import Ecma262.Runtime.StatementAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ScriptSyntax StrictMode AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {f : Features} {src : Source} {n x : Node} {ts us : Grammar.Stream}
    {ρ σ : Env} {r : Realm} {opts : Options}

theorem top_checked (ok : Accepted .script f src n) :
    checkTopLevel .script n = .ok () := by
  have passes := ok.errors
  unfold check checkMode at passes
  exact ((sequence_ok _ _).mp passes).2

theorem local_checked {path : List Nat} {strict : Bool}
    (ok : Accepted .script f src n)
    (found : occurrence n path = some x)
    (query : atPath (scriptIsStrict n) n path = some strict) :
    let cfg := {Entry.config .script f with strict}
    validStatementNode cfg f.callTargets f.catchVariables x = .ok () ∧
      (x.symbol = some .ScriptBody → validLabelsFor cfg x = true) := by
  have passes := ok.errors
  unfold check checkMode at passes
  have checked := ((sequence_ok _ _).mp passes).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have statements := checked.2.1
  unfold validStatements at statements
  simp only [stable,complete,ite_true] at statements
  have checks := checked_at (strict := strict) statements found
  have inherit : (Entry.script.origin.initial n || (Entry.script.config f).moduleGoal ||
      hasUseStrictDirective n) = scriptIsStrict n := by
    simp [scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]
  simp only [inherit] at checks
  have localOk := checks query
  rw [sequence_ok] at localOk
  refine ⟨localOk.1,fun body => ?_⟩
  have guard := localOk.2
  rw [body] at guard
  apply Classical.byContradiction; intro bad
  simp only [bad,ite_false] at guard
  split at guard <;> contradiction

def inner (us : Grammar.Stream) (σ : Env) (x : Node) :=
  Node.production .ScriptBody us σ [x]

theorem body_checked (ok : Accepted .script f src (tree ts us ρ σ x)) :
    let cfg := {Entry.config .script f with strict := scriptIsStrict (tree ts us ρ σ x)}
    validStatementNode cfg f.callTargets f.catchVariables (inner us σ x) = .ok () ∧
    validLabelsFor cfg (inner us σ x) = true := by
  have pos : atPath (scriptIsStrict (tree ts us ρ σ x)) (tree ts us ρ σ x) [0] =
      some (scriptIsStrict (tree ts us ρ σ x)) := by
    cases h : scriptIsStrict (tree ts us ρ σ x) <;> rfl
  have checks := local_checked (x := inner us σ x) ok rfl pos
  exact ⟨checks.1,checks.2 rfl⟩

private theorem outer (check : Labels.Check) (ctx : Labels.Context) :
    Labels.inspect check (tree ts us ρ σ x) ctx =
      Labels.inspect check (inner us σ x) ctx := by
  change (Labels.inspect check (inner us σ x) ctx || false) = _
  exact Bool.or_false _

theorem labels_checked (ok : Accepted .script (sourceFeatures r opts) src (tree ts us ρ σ x)) :
    validLabelsFor (config r {annexB := r.browser} (tree ts us ρ σ x))
      (tree ts us ρ σ x) = true := by
  have exactCfg : config r {annexB := r.browser} (tree ts us ρ σ x) =
      {Entry.config .script (sourceFeatures r opts) with strict := scriptIsStrict (tree ts us ρ σ x)} := by
    simp [config,Entry.config,sourceFeatures,Entry.goal]
  rw [exactCfg]
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,outer]
  exact (body_checked ok).2

theorem no_using (ok : Accepted .script f src (tree ts us ρ σ x))
    (kind : x.symbol = some .StatementList) : StatementErrors.containsUsing x = false := by
  have valid := (body_checked ok).1
  cases x <;> simp [Node.symbol] at kind <;> subst_vars
  all_goals
    simp only [validStatementNode,inner,Node.symbol,StatementErrors.direct,Node.children,
      List.find?_cons,beq_self_eq_true,Option.any_some] at valid
    split at valid
    · contradiction
    · exact Bool.eq_false_iff.mpr (by assumption)

theorem script_scope (ok : Accepted .script f src (tree ts us ρ σ x)) :
    checkScope (inner us σ x) = .ok () := by
  have valid := top_checked ok
  change (do
    checkScope (inner us σ x)
    if containsSymbol (inner us σ x) (.terminal "super") ||
        containsNonterminal (inner us σ x) .NewTarget ||
        !allPrivateIdentifiersValid (inner us σ x) [] then
      throw ModuleSyntaxError.syntaxError : ModuleResult Unit) = .ok () at valid
  exact ((sequence_ok _ _).mp valid).1

theorem nonconflicting (ok : Accepted .script f src (tree ts us ρ σ x))
    (lex : lexicallyDeclaredNames (inner us σ x) = .ok ls)
    (vars : varDeclaredNames (inner us σ x) = .ok vs) :
    ls.Nodup ∧ ls.any vs.contains = false := by
  have ready := script_scope ok
  simp only [checkScope,lex,vars,Bind.bind,Except.bind] at ready
  split at ready
  · contradiction
  · rename_i good
    simpa using good

end Ecma262.Runtime.StatementAudit
