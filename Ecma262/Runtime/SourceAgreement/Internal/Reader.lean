module

public import Ecma262.Runtime.SourceAgreement.Internal.Answers
public import Ecma262.Runtime.Runner.Frontend

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Internal
open Grammar ASI Chart Chart.Total Localization

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

/-- Both the positive tree and the negative proof are fixed by the query.
This also applies to manually supplied cache entries. -/
theorem verdicts (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) : Subsingleton (Runner.Verdict c goal args src) := by
  constructor
  intro a b
  cases a with
  | rejected bad =>
    cases b with
    | rejected => rfl
    | parsed _ p => exact (bad ⟨_,p⟩).elim
  | parsed _ p =>
    cases b with
    | rejected bad => exact (bad ⟨_,p⟩).elim
    | parsed _ q => cases unique h syn internal p q;rfl

def verdict (a : Answer (RefinedText c goal args src)) : Runner.Verdict c goal args src :=
  match a with
  | .yes t p => .parsed t p
  | .no bad => .rejected fun ⟨x,p⟩ => bad x p

def value (a : Runner.Verdict c goal args src) : Option Node :=
  match a with
  | .parsed t _ => some t
  | .rejected _ => none

theorem reader (syn : LexicalAudit.syntactic goal) (budget : Nat) :
    Runner.chartReader budget c goal args src =
      .ok (verdict (totalReadSource c goal args syn src budget)) := by
  rw [Runner.chartReader,dite_eq_left syn]
  cases totalReadSource c goal args syn src budget <;> rfl

theorem readers (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (a b : Nat) :
    Runner.chartReader a c goal args src = Runner.chartReader b c goal args src := by
  rw [reader syn,reader syn,fuel h syn internal a b]

theorem cached (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (budget : Nat)
    (entries : List Runner.Entry) :
    match Runner.lookup c goal args src entries with
    | some v => Runner.chartReader budget c goal args src = .ok v
    | none => True := by
  split
  · rw [reader syn]
    exact congrArg Except.ok ((verdicts h syn internal).allEq _ _)
  · trivial

/-- The reference command relation and the executable reader give
the same result, including the absent-tree case. -/
theorem execution (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (v : Runner.Verdict c goal args src) :
    Executes δ heap (.parse c goal args src) heap (.ok result) ↔ result = value v := by
  constructor
  · intro step
    cases result with
    | none =>
      have e := (verdicts h syn internal).allEq (.rejected (rejection_iff.mp step)) v
      exact congrArg value e
    | some t =>
      have e := (verdicts h syn internal).allEq (.parsed t (parsed_iff.mp step)) v
      exact congrArg value e
  · rintro rfl
    cases v with
    | parsed _ p => exact .parse p
    | rejected bad => exact rejection_iff.mpr bad

private def Preserved (heap next : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .parse .., out => next = heap ∧ ∃ x, out = .ok x
  | _, _, _ => True

private theorem preserved {cmd : Command α} (step : Executes δ heap cmd next out) :
    Preserved heap next cmd out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,_,rfl⟩

theorem deterministic (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (budget : Nat)
    (step : Executes δ heap (.parse c goal args src) next out) :
    next = heap ∧ out = .ok (value (verdict (totalReadSource c goal args syn src budget))) := by
  have normal : next = heap ∧ ∃ x, out = .ok x := preserved step
  obtain ⟨rfl,_,rfl⟩ := normal
  exact ⟨rfl,congrArg Except.ok ((execution h syn internal _).mp step)⟩

/-- This is the actual parse branch of Runner.command, including
cache hits and misses. The next supply may cache new evidence, while
the ECMAScript heap and the reported outcome remain unchanged. -/
theorem command (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (budget : Nat)
    (δ : Dispatch) (evaluate : Runner.Evaluate δ) (s : Runner.Supply) (heap : Heap) :
    Runner.normal (Runner.command δ evaluate {s with reader := Runner.chartReader budget}
      heap (.parse c goal args src)) =
        some (value (verdict (totalReadSource c goal args syn src budget))) := by
  have complete : ∃ result, Runner.command δ evaluate {s with reader := Runner.chartReader budget}
      heap (.parse c goal args src) = .ok result := by
    rw [Runner.command]
    simp only
    cases s.parseIndex.find c goal args src with
    | some v => cases v <;> exact ⟨_,rfl⟩
    | none =>
      rw [reader syn]
      cases verdict (totalReadSource c goal args syn src budget) <;> exact ⟨_,rfl⟩
  obtain ⟨result,ok⟩ := complete
  have eq := (deterministic h syn internal budget result.proof).2
  rw [ok]
  cases result
  simp only at eq
  subst_vars
  rfl

theorem independent (h : Fixed) (syn : LexicalAudit.syntactic goal)
    (internal : Reachable.external goal = false) (a b : Nat)
    (δ : Dispatch) (evaluate : Runner.Evaluate δ) (s t : Runner.Supply) (heap : Heap) :
    Runner.normal (Runner.command δ evaluate {s with reader := Runner.chartReader a}
      heap (.parse c goal args src)) =
    Runner.normal (Runner.command δ evaluate {t with reader := Runner.chartReader b}
      heap (.parse c goal args src)) := by
  rw [command h syn internal,command h syn internal,fuel h syn internal a b]

end Ecma262.Runtime.SourceAgreement.Internal
