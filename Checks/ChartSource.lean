import Ecma262.Grammar.Chart.Budget
import Ecma262.Runtime.SourceAgreement.Theorem
import Ecma262.Runtime.Runner.Frontend

namespace Checks.ChartSource
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.Runner

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}
  {syn : LexicalAudit.syntactic goal = true} {fuel : Nat}

/-- Every result of the executable reader has the corresponding parse
transition for every dispatch and every heap, including dynamic queries. -/
def decoded : Verdict c goal args src → Option Node
  | .parsed tree _ => some tree
  | .rejected _ => none

theorem sound (δ : Dispatch) (h : Heap) (v : Verdict c goal args src) :
    Executes δ h (.parse c goal args src) h (.ok (decoded v)) := by
  cases v with
  | parsed _ ok => exact .parse ok
  | rejected no => exact rejection_iff.mpr no

theorem positive (tree : Chart.Reading c goal args src)
    (read : Chart.Combined.read c goal args syn src fuel = .ok (some tree)) :
    chartReader fuel c goal args src = .ok (.parsed tree.val tree.property) := by
  rw [chartReader,dite_eq_left syn]
  have eq : Chart.totalReadSource c goal args syn src fuel = .yes tree.val tree.property := by
    rw [Chart.sized_eq]
    unfold Chart.readAtBudget
    split
    · rename_i other found
      obtain rfl := Chart.SingleExpression.only_script found
      have eq := SourceAgreement.unique_internal syn rfl other.property tree.property
      cases Subtype.ext eq
      rfl
    · split <;> grind
  rw [eq]

theorem negative (miss : Chart.Combined.read c goal args syn src fuel = .ok none) :
    chartReader fuel c goal args src =
      .ok (.rejected (rejection_iff_no_refined_tree.mp (.inl (Chart.Combined.rejected miss)))) := by
  rw [chartReader,dite_eq_left syn]
  have eq : Chart.totalReadSource c goal args syn src fuel = .no (fun _ ok => ok.derivation.excludes_failure (Chart.Combined.rejected miss)) := by
    rw [Chart.sized_eq]
    unfold Chart.readAtBudget
    split
    · rename_i other _
      exact (other.property.derivation.excludes_failure (Chart.Combined.rejected miss)).elim
    · split <;> grind
  rw [eq]

/-- Failure of the complete primary grammar suffices independently
of the budget, even when the parser takes the total fallback path. -/
theorem negative_all (syn : LexicalAudit.syntactic goal = true) (bad : ParseFailure c goal args src) :
    chartReader fuel c goal args src =
      .ok (.rejected (rejection_iff_no_refined_tree.mp (.inl bad))) := by
  rw [chartReader,dite_eq_left syn]
  cases Chart.totalReadSource c goal args syn src fuel with
  | no => rfl
  | yes _ parsed => exact (parsed.derivation.excludes_failure bad).elim

theorem total (δ : Dispatch) (h : Heap)
    (syn : LexicalAudit.syntactic goal = true) (n : Nat) :
    ∃ v, chartReader n c goal args src = .ok v ∧
      Executes δ h (.parse c goal args src) h (.ok (decoded v)) := by
  rw [chartReader,dite_eq_left syn]
  cases Chart.totalReadSource c goal args syn src n <;> exact ⟨_,rfl,sound δ h _⟩

theorem zero :
    Chart.parse {} .Script [] [] 0 = .error .exhausted := rfl

def inspect (s : String) (fuel := 200000) : Option (Option Nat) := do
  let text ← Grammar.fromUnits (literalUnits s)
  let v ← (chartReader fuel {} .Script [] (UTF16.stringToCodePoints text)).toOption
  return (decoded v).map (·.span.length)

-- The reported span counts the original tokens after virtual semicolons
-- have been removed. Zero disables the initial bounded search.
#guard inspect "2" 0 == some (some 1)
#guard inspect "()" == some none
#guard inspect "(a,);" == some none
#guard inspect "1 +" 0 == some none
#guard inspect "1 +" == some none
#guard inspect "1\n2" == some (some 2)
#guard inspect "const xs = [0,1,2];xs.map(x=>x+1);" == some (some 22)
#guard inspect "`x${1+2}y`;" == some (some 6)
#guard inspect "x/2;" == some (some 4)
#guard inspect "debugger\n/r/g;" == some (some 3)

end Checks.ChartSource
