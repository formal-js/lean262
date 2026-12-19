module

public import Ecma262.Runtime.ExportAudit
public import Ecma262.Runtime.SuperAudit
public import Ecma262.Runtime.ImportAudit.Validation

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage
open Grammar SourceCode ScriptSyntax StrictMode ExportAudit

variable {r : Realm} {opts : Options} {n : Node} {src : Source} {xs : List Article}

theorem labels (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n xs) : validLabelsFor (ModuleBody.cfg r) n = true := by
  cases doc with
  | empty => rfl
  | @body list xs ts ρ us σ items =>
    let inner := Node.production .ModuleBody us σ [list]
    let tree := Node.production .Module ts ρ [inner]
    have localOk := ok.errors
    unfold check checkMode at localOk
    have checked := ((AnnexC.sequence_ok _ _).mp localOk).1
    have complete := ok.parsed.complete
    have stable := Supplemental.normalize_complete complete
    unfold checkTreeMode at checked
    simp only [stable,complete,ite_true,AnnexC.sequence_ok] at checked
    have statements := checked.2.1
    unfold validStatements at statements
    simp only [stable,complete,ite_true] at statements
    have found : AnnexC.occurrence tree [0] = some inner := rfl
    have pass := AnnexC.checked_at statements found (strict := true) rfl
    rw [AnnexC.sequence_ok] at pass
    have test := pass.2
    have guard : validLabelsFor (ModuleBody.cfg r) inner = true := by
      change (if validLabelsFor (ModuleBody.cfg r) inner then pure () else
        if StatementErrors.oversizedLabel inner then throw ModuleSyntaxError.stringLimit
        else throw ModuleSyntaxError.syntaxError : ModuleResult Unit) = .ok () at test
      split at test
      · assumption
      · split at test <;> contradiction
    have wrap (check : Labels.Check) (ctx : Labels.Context) :
        Labels.inspect check tree ctx = Labels.inspect check inner ctx := by
      change (Labels.inspect check inner ctx || false) = _
      exact Bool.or_false _
    change validLabelsFor _ tree = true
    simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
      containsUndefinedContinueTarget,wrap]
    exact guard

def Good (s : ScriptBody) := s.freeBreak = false ∧ s.freeContinue = false

theorem approved (ok : Accepted .module (sourceFeatures r opts) src n)
    (good : ∀ b ∈ bs, Good b) : rejected n bs = false := by
  obtain ⟨a,b,d,e⟩ := SuperAudit.module ok
  have br : bs.any ScriptBody.freeBreak = false := List.any_eq_false.mpr
    (fun s m => Bool.eq_false_iff.mp (good s m).1)
  have ct : bs.any ScriptBody.freeContinue = false := List.any_eq_false.mpr
    (fun s m => Bool.eq_false_iff.mp (good s m).2)
  simp [rejected,ScriptBody.list,br,ct,containsOutsideFunction,a,b,d,e]

theorem assemble (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n xs) (compiled : translateItems r opts xs = .ok bs)
    (good : ∀ b ∈ bs, Good b) :
    ∃ m, moduleSyntax n = .ok m ∧ ModuleBody.compile r n opts = .ok (assembleCode r m bs) := by
  obtain ⟨m,stat,names⟩ := ImportAudit.validateNames (ImportAudit.topLevel ok)
  exact ⟨m,stat,(compile_iff doc).mpr ⟨doc.assemble stat,labels ok doc,
    checked_iff.mp names,bs,compiled,approved ok good,rfl⟩⟩

end Ecma262.Runtime.ModuleCoverage
