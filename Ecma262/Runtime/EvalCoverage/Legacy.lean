module

public import Ecma262.Runtime.LegacyAudit
public import Ecma262.Runtime.Dynamic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.EvalCoverage
open Grammar Grammar.SourceCode Grammar.LegacyFunctions StatementErrors AnnexC LegacyAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {f : Features} {src : Source} {n : Node} {d : Option EvalContext}
variable {r : Realm} {opts : ScriptSyntax.Options}

/-- Eval inherits its strictness from the entry context and the directive
prologue. Use the actual eval checks, including each synthetic if arm. -/
private theorem verified (ok : Accepted (.eval d) f src n) : Every n := by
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
  intro path node found
  obtain ⟨strict,query⟩ := atMode found
    ((Entry.eval d).origin.initial n || ((Entry.eval d).config f).moduleGoal || hasUseStrictDirective n)
    false
  have verified := checked_at statements found query
  rw [sequence_ok] at verified
  refine ⟨⟨_,_,_,verified.1⟩,fun h => ?_⟩
  have arm := verified.2
  rw [h] at arm
  exact arm

/-- Both direct and indirect eval check the outer lexical names before
performing their distinct checks on the caller context. -/
private theorem outer_names (accepted : Accepted (.eval d) f src n) : Legal n := by
  have checks := accepted.errors
  unfold check checkMode at checks
  have top := ((sequence_ok _ _).mp checks).2
  cases StatementAudit.source accepted.parsed with
  | empty => exact ⟨[],rfl⟩
  | @body x ts ρ us σ items =>
    let body := Node.production .ScriptBody us σ [x]
    have names : Legal body := by
      cases h : lexicallyDeclaredNames body with
      | ok ns => exact ⟨ns,h⟩
      | error err =>
        unfold body at h
        simp only [checkTopLevel,checkScope,h] at top
        contradiction
    exact names

private theorem installed (ok : Accepted (.eval d) (sourceFeatures r opts) src n) :
    ∃ extra, Runtime.LegacyFunctions.forCode n r.browser []
      (r.browser || opts.legacyCatchVar) = .ok extra := by
  obtain ⟨names,h⟩ := outer_names ok
  have candidates : ∃ sites, Grammar.LegacyFunctions.candidates n []
      (r.browser || opts.legacyCatchVar) = .ok sites := by
    unfold Grammar.LegacyFunctions.candidates
    rw [h]
    exact succeeds (LegacyAudit.source ok.parsed) (verified ok) _ _ ⟨names,none⟩
      (by intro impossible; contradiction)
  obtain ⟨sites,found⟩ := candidates
  unfold Runtime.LegacyFunctions.forCode
  rw [found]
  cases r.browser <;> exact ⟨_,rfl⟩

/-- Installing Annex B legacy sites cannot introduce a translation gap
for any body produced from accepted eval source. -/
theorem legacy (ok : Accepted (.eval d) (sourceFeatures r opts) src n) (b : ScriptBody) :
    ∃ code, ScriptSyntax.withLegacySites
      {annexB := r.browser, strict := (Entry.eval d).origin.initial n} opts n [] b = .ok code := by
  unfold ScriptSyntax.withLegacySites
  split
  · exact ⟨_,rfl⟩
  · obtain ⟨sites,done⟩ := installed ok
    simp only [done]
    exact ⟨_,rfl⟩

end Ecma262.Runtime.EvalCoverage
