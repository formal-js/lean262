import Ecma262.RegExp.Reader
import Ecma262.RegExp.AnnexAudit.Counterexample

namespace Checks.ReadComplete
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.PatternGrammar
open Reader Reader.Forests

/-- Every derivation of a fixed span is present, even if another
derivation shares its endpoint. In particular, existential tests on
the returned list apply to arbitrary syntax-dependent predicates. -/
theorem all_derivations {find : Chart.Lookup c Chart.CheckFailure}
    {trees : All (Chart.D c ρ body src rest)}
    {safe : body.all (Chart.LexicalTotal.Rank.allowed false)}
    {small : Chart.LexicalTotal.Rank.width body ≤ 14}
    (_checked : enumerate find ρ body src rest safe small = .ok trees)
    (P : Chart.D c ρ body src rest → Prop) :
    (∃ d ∈ trees.val, P d) ↔ ∃ d, P d :=
  ⟨fun ⟨d,_,ok⟩ => ⟨d,ok⟩,fun ⟨d,ok⟩ => ⟨d,trees.property _,ok⟩⟩

/-- An endpoint collision does not force us to assume either identical
capture counts or a unique valid syntax tree. -/
theorem wide_complete {trees : All (Pattern annex unicode sets named src maxCaptures)}
    (valid : accepted annex unicode sets named src tree) :
    ∃ d ∈ trees.val, root d = tree ∧
      countLeftCapturingParensWithin (root d) = countLeftCapturingParensWithin tree := by
  obtain ⟨d,rfl⟩ := accepted_wide valid
  exact ⟨d,trees.property _,rfl,rfl⟩

theorem settled {result : {t : Option Node // ParsePattern annex src u v t}}
    (_checked : Reader.read annex src u v fuel = .ok result) :
    result.val.isSome = true ↔ ∃ tree, success annex src u v tree := by
  obtain ⟨_|tree,h⟩ := result
  · exact ⟨by intro yes; contradiction,fun valid => False.elim (h valid)⟩
  · exact ⟨fun _ => ⟨_,h⟩,fun _ => rfl⟩

/-- A successful syntax proof can no longer be missed because of an
unresolved alternative, capture count or early error. The only remaining
exception comes from the checked chart and its search budget. -/
theorem complete_except_chart (valid : ∃ tree, success annex src u v tree) (fuel : Nat) :
    (∃ result, Reader.read annex src u v fuel = .ok result ∧ result.val.isSome = true) ∨
    ∃ why, Reader.read annex src u v fuel = .error (.chart why) := by
  cases h : decidePattern annex src u v fuel with
  | ok result =>
    have found : Reader.read annex src u v fuel = .ok result := by rw [Reader.read,h]; rfl
    exact .inl ⟨result,found,(settled found).mpr valid⟩
  | error e => exact .inr ⟨e,by rw [Reader.read,h]; rfl⟩

theorem rejected_except_chart (invalid : ParsePattern annex src u v none) (fuel : Nat) :
    Reader.read annex src u v fuel = .ok ⟨none,invalid⟩ ∨
    ∃ why, Reader.read annex src u v fuel = .error (.chart why) := by
  cases h : decidePattern annex src u v fuel with
  | ok result =>
    obtain ⟨_|tree,witness⟩ := result
    · exact .inl (by rw [Reader.read,h]; rfl)
    · exact False.elim (invalid ⟨tree,witness⟩)
  | error e => exact .inr ⟨e,by rw [Reader.read,h]; rfl⟩

theorem budget_stability
    (first : Reader.read annex src u v a = .ok x)
    (second : Reader.read annex src u v b = .ok y) :
    x.val.isSome = y.val.isSome :=
  Bool.eq_iff_iff.mpr ((settled first).trans (settled second).symm)

/-- The unbudgeted entry point decides acceptance for every input,
including ambiguous syntax. This theorem does not presume that every
successful interpretation returns the same tree. -/
theorem total_acceptance (annex : Bool) (src : Source) (u v : Bool) (n : Nat) :
    (totalRead annex src u v n).val.isSome = true ↔ ∃ tree, success annex src u v tree := by
  obtain ⟨_|tree,h⟩ := totalRead annex src u v n
  · exact ⟨by intro yes; contradiction,fun valid => False.elim (h valid)⟩
  · exact ⟨fun _ => ⟨_,h⟩,fun _ => rfl⟩

theorem total_rejection (annex : Bool) (src : Source) (u v : Bool) (n : Nat) :
    (totalRead annex src u v n).val = none ↔ ParsePattern annex src u v none := by
  obtain ⟨_|tree,h⟩ := totalRead annex src u v n
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨by intro yes; contradiction,fun no => False.elim (no ⟨_,h⟩)⟩

theorem total_agreement (annex : Bool) (src : Source) (u v : Bool) (n k : Nat) :
    (totalRead annex src u v n).val.isSome = (totalRead annex src u v k).val.isSome :=
  Bool.eq_iff_iff.mpr ((total_acceptance ..).trans (total_acceptance ..).symm)

theorem total_literal (literal : Node) (annex : Bool) (n : Nat) :
    (∃ x, totalLiteralValid annex literal n = .ok x) ↔ readable literal = true := by
  constructor
  · rintro ⟨ok|bad,_⟩
    · exact readable_valid ok.down
    · exact readable_error bad.down
  · intro available
    unfold totalLiteralValid validateLiteral
    split
    · rename_i missing
      simp [readable,missing] at available
    · rename_i b f matched
      split
      · rename_i flags
        split
        · simp only [Except.bind,Bind.bind]
          split <;> exact ⟨_,rfl⟩
        · rename_i large
          simp [readable,matched,flags,large] at available
      · exact ⟨_,rfl⟩

private def points (s : String) : Source := s.toList.map fun c =>
  ⟨c.toNat,by
    have h := c.valid
    unfold UInt32.isValidChar Nat.isValidChar at h
    change c.val.toNat < 1114112
    omega⟩

private def result (s : String) (u : Bool := false) : Option Bool :=
  (Reader.read true (points s) u false 200000).toOption.map (fun d => d.val.isSome)

private def collision (s : String) : Bool :=
  (readPass true false false false (points s) 200000).toOption.isNone && result s == some false

-- The cheap recognizer misses these. A rejection now accounts for
-- every interpretation of braces, boundaries and class escapes.
#guard collision "a{3,2}"
#guard collision "{3,2}"
#guard collision "a{3,2}{3}"
#guard collision "\\b*"
#guard collision "(?=\\b*)"
#guard collision "(?=x){2,1}"
#guard collision "[z-a]\\d"
#guard result "a{2,3}" == some true
#guard result "a{3" == some true
#guard result "\\b{" == some true
#guard result "(?=x){1,2}" == some true
#guard result "(?<x>a)\\1\\k<y>" == some false
#guard result "(?<x>a)\\1\\k<x>" == some true

-- Preserve the pinned Annex B treatment of omitted parameters and
-- modifier conflicts. In Unicode mode the ordinary early error applies.
#guard result "(?<x>)+[\\k]+" == some true
#guard result "(?i-i:)" == some true
#guard result "(?i-i:)" true == some false

-- The inner assertion has a raw derivation, while its matching
-- competitor is unavailable under recursive priority.
open AnnexAudit.Counterexample in
private def comparePriority : Option (Bool × Bool) := do
  let cfg := AnnexAudit.Priority.cfg
  let find := Chart.lookup cfg 200000
  let raw ← (competes find env (input expression) rulesAssertion_B[6]).toOption
  let all := Chart.totalLookup cfg
  let full ← (compete all (exactPriority all) env
    (input expression) .Assertion rulesAssertion_B[6] (by exact List.getElem_mem ..)).toOption
  return (@decide _ raw,@decide _ full)

#guard comparePriority == some (true,false)

-- Even a zero optimization budget still gives a certified answer.
#guard (totalRead true (points "a{3,2}") false false 0).val.isNone
#guard (totalRead true (points "(?<x>a)\\k<x>") false false 0).val.isSome
#guard (totalRead false (points "[a&&b]") false true 0).val.isSome
#guard (totalRead false (points "[a&&b]") true true 0).val.isNone

end Checks.ReadComplete
