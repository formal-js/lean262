import Ecma262.Runtime.SourceRejection
import Checks.ParseFailure
import Checks.RegExpLiteral
import Checks.Modules

namespace Checks.SourceRejection
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.SourceRejection Runtime.Conformance

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable (δ : Dispatch) (h : Heap) (r : Realm) (opts : ScriptSyntax.Options)
    (o : ObjectId) (tail : Source)

/-- Even with an arbitrary suffix, '@' cannot start an unextended
Script. The parse error is a fresh SyntaxError and cannot be aliased
with a previously allocated object. -/
theorem script_at (web : r.browser = false) (fresh : h.objects o = none) :
    let result := diagnosed r h o
    Runs δ h (parseScript r (.points (64 :: tail)) none opts) result
      (.ok (.error {first := o})) ∧
    syntaxDiagnostic r result {first := o} ∧ result.scripts = h.scripts ∧
      ∀ other, h.objects other ≠ none → result.objects other = h.objects other := by
  have fail : rejected .script (sourceFeatures r opts) (64 :: tail) := by
    refine .inl ?_
    change Grammar.ParseFailure {annexB := r.browser} .Script [] _
    rw [web]
    exact ParseFailure.illegal_at _
  exact ⟨script fail fresh,diagnostic _ _ _,rfl,fun other live =>
    Heap.get_other _ _ _ _ (by intro eq; subst other; contradiction)⟩

theorem module_at_failure :
    Grammar.ParseFailure {strict := true,moduleGoal := true} .Module [] (64 :: tail) := by
  have closed : Grammar.ParseFailure.Closed {strict := true,moduleGoal := true}
      ParseFailure.atSign 64 := by decide +kernel
  refine Grammar.ParseFailure.Dead.next (by intro eq; contradiction) ?_
  intro t move
  cases move with
  | discard _ step _ | emit _ _ step _ =>
    exact False.elim (Grammar.ParseFailure.Closed.noLexical closed
      (nt := .InputElementHashbangOrRegExp) (tail := tail) (by decide) step.recognized)

theorem module_at (web : r.browser = false) (fresh : h.objects o = none) :
    Runs δ h (parseSourceModule r (.points (64 :: tail)) none opts) (diagnosed r h o)
      (.ok (.error {first := o})) ∧
    ¬∃ tree, SourceCode.Accepted .module (sourceFeatures r opts) (64 :: tail) tree := by
  have fail : Grammar.ParseFailure (ModuleBody.cfg r) .Module [] (64 :: tail) := by
    unfold ModuleBody.cfg
    rw [web]
    exact module_at_failure tail
  exact ⟨sourceModule (.inl fail) fresh,fun ⟨_,ok⟩ => ok.parsed.derivation.excludes_failure fail⟩

open RegExpLiteral in
theorem duplicate_modifier :
    let literal := root (expression emptyGroup (addFlag globalFlag 103 rfl))
    Runs δ h (validateLiterals false literal) h (.error (.fault .syntaxError)) ∧
      ∃ l ∈ regularExpressions literal, RegExp.literalEarlyError false l := by
  intro literal
  have run : Runs δ h (validateLiterals false literal) h (.error (.fault .syntaxError)) :=
    .step (.invalidLiteral ⟨[40,41],[103,103],rfl,.inl rfl⟩) .done
  exact ⟨run,(invalidLiteral run).2⟩

theorem empty_module (m : ModuleId) (fresh : h.modules m = none) :
    ∃ h', Runs δ h (parseSourceModule r (.points []) none opts) h' (.ok (.ok m)) ∧
      h'.modules m = some (Modules.emptyRecord r) := by
  have ok : SourceCode.Accepted .module (sourceFeatures r opts) [] (Modules.emptyTree r) :=
    ⟨Modules.parsed r,rfl,rfl,fun _ mem => False.elim (List.not_mem_nil mem)⟩
  exact moduleStored (code := ⟨{},[],[],_⟩) ok rfl fresh

theorem no_overwrite (h' : Heap) (errors : SyntaxErrors)
    (used : h.objects errors.first ≠ none) :
    ¬Runs δ h (parseScript r (.points tail) none opts) h' (.ok (.error errors)) ∧
    ¬Runs δ h (parseSourceModule r (.points tail) none opts) h' (.ok (.error errors)) :=
  ⟨fun run => used (scriptError run).1.fresh,fun run => used (moduleError run).1.fresh⟩

end Checks.SourceRejection
