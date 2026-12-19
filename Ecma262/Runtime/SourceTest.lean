module

public import Ecma262.Runtime.SourceCoverage

@[expose] public section

namespace Ecma262.Runtime.SourceTest
open Grammar SourceCode SourceDecision SourceAgreement Chart.Total

variable {entry : Entry} {f : Features} {src : Source} {test : Node → Bool}
    {a b budget : Nat} {compile : Node → Except ε α}

/-- Decide acceptance first. No compiler or execution is used to
determine the result of the subsequent structural test. -/
def read (entry : Entry) (f : Features) (src : Source) (budget : Nat) :
    Answer (Accepted entry f src) :=
  accepts (entry := entry) (f := f)
    (Internal.single fixed (by cases entry <;> rfl) (by cases entry <;> rfl)
      (Chart.totalReadSource _ _ _ (by cases entry <;> rfl) src budget)) budget

def checkTree (entry : Entry) (test : Node → Bool) (f : Features) (src : Source)
    (budget := 200000) : Option Bool :=
  match read entry f src budget with
  | .yes tree _ => some (test tree)
  | .no _ => none

theorem check_some {answer : Bool} :
    checkTree entry test f src budget = some answer ↔
      ∃ n, Accepted entry f src n ∧ test n = answer := by
  unfold checkTree
  cases read entry f src budget with
  | no bad => exact ⟨by intro h; contradiction,fun ⟨_,ok,_⟩ => (bad _ ok).elim⟩
  | yes tree good =>
    refine ⟨fun h => ⟨_,good,Option.some.inj h⟩,?_⟩
    rintro ⟨n,ok,val⟩
    cases unique_source good.parsed ok.parsed
    exact congrArg some val

theorem check_none : checkTree entry test f src budget = none ↔ ∀ n, ¬Accepted entry f src n := by
  unfold checkTree
  cases read entry f src budget with
  | no bad => exact ⟨fun _ => bad,fun _ => rfl⟩
  | yes tree good => exact ⟨by intro h; contradiction,fun no => (no _ good).elim⟩

theorem independent : checkTree entry test f src a = checkTree entry test f src b := by
  unfold checkTree
  rw [Internal.answers (fun _ _ p q => unique_source p.parsed q.parsed)
    (read entry f src a) (read entry f src b)]

theorem decision (proof : ∀ {n}, Accepted entry f src n → test n = true → ∃ body, compile n = .ok body)
    (good : checkTree entry test f src budget = some true) :
    ∃ n, Accepted entry f src n ∧ WellTranslated entry f src compile := by
  obtain ⟨n,ok,h⟩ := check_some.mp good
  refine ⟨n,ok,?_⟩
  intro t parsed
  cases unique_source ok.parsed parsed.parsed
  exact proof ok h

end Ecma262.Runtime.SourceTest
