module

public import Ecma262.Runtime.SourceSuccess.Validation

@[expose] public section

namespace Ecma262.Runtime.SourceSuccess
open Grammar Grammar.SourceCode Conformance

variable {δ : Dispatch} {r : Realm} {h h' : Heap} {tree : Node}
    {opts : ScriptSyntax.Options} {host : Option Nat} {text : SourceText} {src : Source}

theorem checked {result : ModuleResult Unit} (run : Runs δ h (checkSourceResult result) h' (.ok ())) :
    h' = h ∧ result = .ok () := by
  cases result with
  | ok u => cases u; cases run; exact ⟨rfl,rfl⟩
  | error e =>
    cases e
    all_goals first | exact False.elim (issued run) | cases run

theorem no_syntax_failure {e : Syntax.Gap} {x : α}
    (run : Runs δ h (syntaxFailure e) h' (.ok x)) : False := by
  cases e
  all_goals first | exact issued run | cases run

/-- A successful ParseScriptCode returns the same tree produced by the
refined grammar, in the original heap. The early-error and literal
checks are consequences of execution, not extra assumptions. -/
theorem script_code_translation (run : Runs δ h (parseScriptCode r text opts) h' (.ok tree)) :
    h' = h ∧ Accepted .script (sourceFeatures r opts) text.pointsOf tree ∧
      ∃ body, ScriptSyntax.translatedScript r opts {annexB := r.browser} tree = .ok body := by
  cases run with
  | step cmd rest =>
    have data := evidence cmd
    rename_i mid response
    cases response with
    | error => exact False.elim data
    | ok value =>
      cases value with
      | none => cases rest
      | some t =>
        change mid = h ∧ ASI.RefinedText {annexB := r.browser} .Script [] text.pointsOf t at data
        obtain ⟨rfl,parsed⟩ := data
        simp only [Program.bind,parsed.ready,ite_true] at rest
        obtain ⟨_,_,lits,checkedTail⟩ := bind_ok rest
        obtain ⟨rfl,regular⟩ := sourceValidated lits
        obtain ⟨_,_,sourceRun,work⟩ := bind_ok checkedTail
        obtain ⟨rfl,checks⟩ := checked sourceRun
        split at work
        · exact False.elim (no_syntax_failure work)
        · rename_i body translated
          cases work
          exact ⟨rfl,accepted parsed checks regular,body,translated⟩

theorem script_code (run : Runs δ h (parseScriptCode r text opts) h' (.ok tree)) :
    h' = h ∧ Accepted .script (sourceFeatures r opts) text.pointsOf tree := by
  obtain ⟨same,ok,_⟩ := script_code_translation run
  exact ⟨same,ok⟩

theorem script {id : Nat} (run : Runs δ h (parseScript r text host opts) h' (.ok (.ok id))) :
    ∃ tree, Accepted .script (sourceFeatures r opts) text.pointsOf tree ∧
      h.scripts id = none ∧ h'.scripts id = some ⟨r,tree,host⟩ := by
  unfold parseScript at run
  obtain ⟨_,tree,read,store⟩ := bind_ok (reported run)
  obtain ⟨rfl,ok⟩ := script_code read
  exact ⟨tree,ok,issued store⟩

def record (r : Realm) (host : Option Nat) (tree : Node) (code : ModuleBody.Code) : ModuleRecord :=
  {realm := r,hostDefined := host,code := .source tree code.entries (ModuleBody.containsAwait tree)}

theorem module_code {id : ModuleId}
    (run : Runs δ h (parseModule r src host opts) h' (.ok id)) :
    ∃ tree code, Accepted .module (sourceFeatures r opts) src tree ∧
      ModuleBody.compile r tree opts = .ok code ∧
      h.modules id = none ∧ h'.modules id = some (record r host tree code) := by
  cases run with
  | step cmd rest =>
    have data := evidence cmd
    rename_i mid response
    cases response with
    | error => exact False.elim data
    | ok value =>
      cases value with
      | none => cases rest
      | some t =>
        change mid = h ∧ ASI.RefinedText (ModuleBody.cfg r) .Module [] src t at data
        obtain ⟨rfl,parsed⟩ := data
        simp only [Program.bind,parsed.ready,ite_true] at rest
        obtain ⟨_,_,lits,checkedTail⟩ := bind_ok rest
        obtain ⟨rfl,regular⟩ := sourceValidated lits
        obtain ⟨_,_,sourceRun,work⟩ := bind_ok checkedTail
        obtain ⟨rfl,checks⟩ := checked sourceRun
        split at work
        · exact False.elim (no_syntax_failure work)
        · rename_i code compiled
          exact ⟨t,code,accepted parsed checks regular,compiled,issued work⟩

theorem source_module {id : ModuleId}
    (run : Runs δ h (parseSourceModule r text host opts) h' (.ok (.ok id))) :
    ∃ tree code, Accepted .module (sourceFeatures r opts) text.pointsOf tree ∧
      ModuleBody.compile r tree opts = .ok code ∧
      h.modules id = none ∧ h'.modules id = some (record r host tree code) :=
  module_code (reported run)

theorem scriptSuccess (p : Profile) (ext : Extensions) (h : Heap) :
    ∀ src h' id,
      Runs p.dispatch h (parseScript p.realm (.points src) none p.opts) h' (.ok (.ok id)) →
        (∃ tree, Accepted .script p.features src tree) ∨
        Nonempty (AdditionalSource ext .script p.features src) := by
  intro src h' id run
  obtain ⟨tree,ok,_⟩ := script run
  exact .inl ⟨tree,ok⟩

theorem moduleSuccess (p : Profile) (ext : Extensions) (h : Heap) :
    ∀ src h' id,
      Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts) h' (.ok (.ok id)) →
        (∃ tree, Accepted .module p.features src tree) ∨
        Nonempty (AdditionalSource ext .module p.features src) := by
  intro src h' id run
  obtain ⟨tree,_,ok,_⟩ := source_module run
  exact .inl ⟨tree,ok⟩

end Ecma262.Runtime.SourceSuccess
