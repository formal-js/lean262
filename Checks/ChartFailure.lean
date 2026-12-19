import Ecma262.Grammar.Chart.Failure

namespace Checks.ChartFailure
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart
open ASI

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}
  {syn : LexicalAudit.syntactic goal = true} {fuel : Nat}

/-- The decision projection discards the actual Dead certificate only
after the search returned it. -/
def status (answer : Except CheckFailure (Option (PLift (ParseFailure c goal args src)))) :
    Option Bool := answer.toOption.map Option.isSome

theorem no_tree (answer : Except CheckFailure (Option (PLift (ParseFailure c goal args src))))
    (rejected : status answer = some true) : ¬ ∃ tree, TextDerivation c goal args src tree := by
  apply ParseFailure.iff_no_tree.mp
  cases answer with
  | error => contradiction
  | ok opt =>
    cases opt with
    | none => cases rejected
    | some cert => exact cert.down

theorem safe_for_all_trees (p : TextDerivation c goal args src tree) :
    status (rejectSource c goal args syn src fuel) ≠ some true :=
  fun hit => no_tree _ hit ⟨_,p⟩

theorem query_error {err : CheckFailure}
    (miss : Failure.seek (lookup c fuel) (selectContext c goal args syn fuel)
      syn (tests c goal args fuel) (Failure.roleTests c goal args fuel) src = .error err) :
    rejectSource c goal args syn src fuel = .error err := by
  unfold rejectSource
  split <;> rename_i checked <;> rw [miss] at checked <;> cases checked
  rfl

/-- The final insertion would make a valid grammar tree for
EmptyStatement. Nevertheless, *every* path to that semicolon has the
protected role. This is the role check independently of chart fuel. -/
theorem protected_empty (c : Config) : ¬ Failure.CanInsert c .EmptyStatement [] [] semi [] := by
  rintro ⟨role,gap,kind,reach,allowed,same⟩
  change Prefix.permitsGap (some false) gap = true at same
  have off : gap = false := by cases gap <;> first | rfl | cases same
  subst gap
  change Reaches c semi [] (fun _ => false) .other [.call .EmptyStatement []] []
    role false kind at reach
  suffices ∀ left, Reaches c semi [] (fun _ => false) .other [.call .EmptyStatement []]
      left role false kind → False from this [] reach
  clear reach
  intro left reach
  cases reach with
  | prior _ tail => cases tail
  | call rule _ _ sub =>
    change _ ∈ rulesEmptyStatement at rule
    simp only [rulesEmptyStatement,List.mem_singleton] at rule
    subst_vars
    cases sub with
    | word => cases allowed
    | prior _ tail => cases tail

theorem reject_empty (c : Config) : ParseFailure c .EmptyStatement [] [] := by
  refine ParseFailure.Dead.eof rfl ?_ (Failure.blocked (by decide) ?_)
  · intro parse
    change Parse c .EmptyStatement [] [] at parse
    suffices ∀ ts, Parse c .EmptyStatement [] ts → ts = [] → False from
      False.elim (this [] parse rfl)
    clear parse
    intro ts parse empty
    cases parse with
    | call rule _ sub _ tail =>
      change _ ∈ rulesEmptyStatement at rule
      simp only [rulesEmptyStatement,List.mem_singleton] at rule
      subst_vars
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
      cases sub
  · intro possible
    have screen : Failure.Screen c .EmptyStatement [] [] [semi] [true] := possible.2.1
    exact protected_empty c screen.1

private def source (s : String) : Source :=
  s.toList.map (fun c => ⟨c.val.toNat,by have := c.valid; omega⟩)

private def trial (s : String) (budget := 200000) :=
  status (rejectScript {} (source s) budget)

-- Incomplete verification is never confused with certified rejection.
#guard trial "1x" 0 == none
#guard trial "" == some false
#guard trial ";" == some false
-- Maximal munch, a forbidden follower of NumericLiteral, and a quote
-- without any complete StringLiteral.
#guard trial "1x" == some true
#guard trial "\"" == some true
-- Complete lexical paths, but neither EOF choice parses.
#guard trial "1+" == some true
#guard trial "{x:" == some true
#guard trial "var x =" == some true
-- Different treatment of a line break, including inside a comment.
#guard trial "1 2" == some true
#guard trial "1\n2" == some false
#guard trial "a/*\n*/b" == some false
#guard trial "throw\n1" == some true
-- A changed slash match after debugger is justified, while a permitted
-- division after an identifier cannot be rescanned as a regexp.
#guard trial "debugger\n/x/" == some false
#guard trial "a\n/x/" == some true
-- Early errors lie outside the primary-grammar failure certificate.
#guard trial "let x; let x;" == some false
-- A virtual semicolon cannot supply the missing loop body or an
-- omitted then-statement. A do-while terminator has the special rule.
#guard trial "for(;;)" == some true
#guard trial "if(true)" == some true
#guard trial "do;while(true)x" == some false
#guard status (rejectSource {} .EmptyStatement [] (by decide) [] 200000) == some true
-- Changing the parse goal genuinely changes the rejection question.
#guard status (rejectSource {} .DebuggerStatement [] (by decide) [] 200000) == some true
#guard status (rejectSource {} .DebuggerStatement [] (by decide) (source "debugger") 200000) ==
  some false

end Checks.ChartFailure
