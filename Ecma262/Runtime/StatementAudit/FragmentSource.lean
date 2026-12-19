module

public import Ecma262.Runtime.StatementAudit
public import Ecma262.Runtime.StatementAudit.Fragment
public import Ecma262.Runtime.SourceTest

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Fragment
open ScriptSyntax ReferenceRecords Grammar SourceCode SourceAgreement SourceDecision Chart.Total Conformance

variable {p : Profile} {src : Source} {n : Node} {budget : Nat}

/-- No compiler call. A negative test on an accepted tree means the
uniform proof does not apply. The tree may still translate successfully. -/
def checkSource (f : Features) (src : Source) (budget := 200000) : Option Bool :=
  SourceTest.checkTree .script covers f src budget

theorem check_some {f : Features} {b : Bool} :
    checkSource f src budget = some b ↔ ∃ n, Accepted .script f src n ∧ covers n = b :=
  SourceTest.check_some

theorem decision (test : checkSource p.features src budget = some true) :
    ∃ n, Accepted .script p.features src n ∧ WellTranslated .script p.features src (scripts p) :=
  SourceTest.decision (test := covers) (fun ok h => translated ok h) test

theorem no_gap (test : checkSource p.features src budget = some true)
    (answer : SourceDecision.Result .script p.features src (scripts p)) : SourceCoverage.gap answer = false := by
  obtain ⟨_,_,h⟩ := decision (p := p) test
  exact (SourceCoverage.gap_free answer).mpr h

theorem installs {h : Heap} {id : Nat} (test : checkSource p.features src budget = some true)
    (free : h.scripts id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ n h', Accepted .script p.features src n ∧
      Runs δ h (parseScript p.realm (.points src) host p.opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨p.realm,n,host⟩ := by
  obtain ⟨n,ok,clean⟩ := check_some.mp test
  obtain ⟨h',run,live⟩ := stored ok clean free δ host
  exact ⟨n,h',ok,run,live⟩

/-- The source test provides both installation and the exact evaluation
relation of the resulting record. Evaluation is allowed to throw,
complete normally, or have no finite derivation. -/
theorem execution_plan {h : Heap} {id : Nat}
    (test : checkSource p.features src budget = some true)
    (free : h.scripts id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ n h' body parts, Accepted .script p.features src n ∧ covers n = true ∧
      Runs δ h (parseScript p.realm (.points src) host p.opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨p.realm,n,host⟩ ∧
      Assembly (base p.realm) p.realm p.opts n body parts ∧
      ∀ (δ' : Dispatch) (start : Heap), start.scripts id = some ⟨p.realm,n,host⟩ →
        run δ' (evaluateScriptRecord id p.opts) start = evaluate δ' p.realm id body parts start := by
  obtain ⟨n,ok,clean⟩ := check_some.mp test
  obtain ⟨h',install,live⟩ := stored ok clean free δ host
  obtain ⟨t,body,parts,_,_,found,plan,meaning⟩ := record install
  rw [live] at found
  cases found
  exact ⟨n,h',body,parts,ok,clean,install,live,plan,meaning⟩

end Ecma262.Runtime.StatementAudit.Fragment
