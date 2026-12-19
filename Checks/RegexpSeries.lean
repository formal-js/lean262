import Ecma262.Grammar.Chart.SingleExpression.Lexer

namespace Checks.RegexpSeries
open Ecma262 Ecma262.Grammar Chart.SingleExpression.Lexer FormatControls

variable {c : Config} {n k : NT}

/-- Previous left-recursive implementation with direct source-order appends. -/
private def prior (c : Config) (n k : NT)
    (empty : ⟨[],[],.always⟩ ∈ productions c n)
    (more : ⟨[],[.call n [],.call k []],.always⟩ ∈ productions c n)
    (stop : Source → Bool) (one : (s : Source) → Option (Span c k s))
    (src : Source) : Option (Span c n src) :=
  -- Each successful iteration consumes at least one code point.
  -- A structural budget avoids measuring all remaining input at
  -- every opening bracket. Exhaustion here simply declines the path.
  let rec go (budget acc rest : Source) (eq : src = acc ++ rest)
      (old : Reads c n acc) : Option (Span c n src) := do
    if stop rest then return ⟨acc,rest,eq,old⟩
    match budget with
    | [] => none
    | _::tail =>
      let piece ← one rest
      go tail (acc ++ piece.part) piece.rest (by rw [List.append_assoc,←piece.split,←eq])
        (pair more old piece.read)
  go src [] src rfl (by
    intro env body rest finish next
    exact .call (part := []) (ts := rest) empty (by simp) .done rfl next)

private theorem extend_eq {x y : Source}
    (more : ⟨[],[.call n [],.call k []],.always⟩ ∈ productions c n)
    (left : Reads c n x.reverse) (right : Reads c k y) :
    HEq (@extend c n k x y more left right) (@pair c n x.reverse y n k more left right) := by
  let castAppend (z : Source) (eq : z = x.reverse ++ y) : Reads c n z := by
    intro env body rest finish next
    rw [eq]
    exact pair more left right next
  have h (z : Source) (eq : z = x.reverse ++ y) :
      HEq (@castAppend z eq) (@pair c n x.reverse y n k more left right) := by
    cases eq
    rfl
  exact h (y.reverse ++ x).reverse (by simp)

private theorem exact_go (c : Config) (n k : NT)
    (more : ⟨[],[.call n [],.call k []],.always⟩ ∈ productions c n)
    (stop : Source → Bool) (one : (s : Source) → Option (Span c k s))
    (src budget rev rest : Source) (eq : src = rev.reverse ++ rest)
    (old : Reads c n rev.reverse) :
    series.go c n k more stop one src budget rev rest eq old =
      prior.go c n k more stop one src budget rev.reverse rest eq old := by
  induction budget generalizing rev rest with
  | nil => rw [series.go,prior.go]
  | cons p tail ih =>
    rw [series.go,prior.go]
    split
    · rfl
    cases h : one rest with
    | none => rfl
    | some piece =>
      simp only [bind,Option.bind]
      rw [ih]
      congr 1
      · simp
      · apply proof_irrel_heq
      · exact extend_eq more old piece.read

/-- For every grammar, scanner and stopping condition the reversed
accumulator returns exactly the same dependent result, including
the derivation builder and all cases of exhaustion or failure. -/
theorem exact_series : series = prior := by
  funext c n k empty more stop one src
  exact exact_go c n k more stop one src src [] src rfl _

end Checks.RegexpSeries
