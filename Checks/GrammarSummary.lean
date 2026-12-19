import Ecma262.Grammar.Summary

namespace Checks.GrammarSummary
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Summary
open RegExp.PatternGrammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem scripts (c : Config) (off : c.annexB = false) (xs : List Node) (ts : Grammar.Stream) :
    (∃ d : Parse c .Script [] ts, d.forest = xs) ↔
    (∃ d : Goal c .Script [] ts, d.forest = xs) :=
  (correspondence .scripts 0 (n := .Script) rfl c off).2.2 [] ts xs

theorem shared :
    (entries .expressions)[42]? = some .AwaitExpression ∧
    (entries .functions)[34]? = some .AwaitExpression ∧
    (resolve .AwaitExpression).locations = [(.expressions,42),(.functions,34)] :=
  ⟨rfl,rfl,rfl⟩

theorem overrides (c : Config) :
    (productions c .ForInOfStatement = rows .ForInOfStatement ↔
      (c.annexB && !c.strict) = false) ∧
    (productions c .Comment = rows .Comment ↔ (c.annexB && !c.moduleGoal) = false) ∧
    (productions c .Term = rows .Term ↔ (c.annexB && !c.unicodePattern) = false) :=
  ⟨same c _,same c _,same c _⟩

theorem numeric (c : Config) (xs : List Node) (ts : Grammar.Stream) :
    (∃ d : Parse c .StringNumericLiteral [] ts, d.forest = xs) ↔
    (∃ d : Goal c .StringNumericLiteral [] ts, d.forest = xs) :=
  RuntimePart.forests .numbers (.head _) (by intro h; cases h) xs

theorem offsets (c : Config) (xs : List Node) (ts : Grammar.Stream) :
    (∃ d : Parse c .UTCOffset [] ts, d.forest = xs) ↔
    (∃ d : Goal c .UTCOffset [] ts, d.forest = xs) :=
  RuntimePart.forests .offsets (.head _) (by intro h; cases h) xs

theorem patterns (c : Config) (unicode : c.unicodePattern = true)
    (xs : List Node) (ts : Grammar.Stream) (args : List Argument) :
    (∃ d : Parse c .Pattern args ts, d.forest = xs) ↔
    (∃ d : Goal c .Pattern args ts, d.forest = xs) :=
  RuntimePart.forests .patterns (.head _) (fun _ => .inr unicode) xs

theorem html :
    Nonempty (Parse {annexB := true} .Comment [] opening) ∧
    ¬Nonempty (Goal {annexB := true} .Comment [] opening) ∧
    ¬Nonempty (Parse {annexB := true,moduleGoal := true} .Comment [] opening) :=
  ⟨(opening_comment _).1.mpr ⟨rfl,rfl⟩,(opening_comment _).2,
    fun d => by cases ((opening_comment _).1.mp d).2⟩

open Surrogates

private def high : Source := [68,56,51,68]
private def low : Source := [100,101,48,48]

private theorem hi : Four high .lead := by
  refine ⟨rfl,?_,fun _ => rfl⟩
  intro p h
  simp only [high,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

private theorem lo : Four low .trail := by
  refine ⟨rfl,?_,fun _ => rfl⟩
  intro p h
  simp only [low,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

/-- For D83D followed by de00, the one-lead alternative is ineligible
at the same position, even if more escapes follow the pair. -/
theorem pair_wins (c : Config) (ρ : Env) (tail : Grammar.Stream) :
    let args := [Argument.on .UnicodeMode]
    (∃ d : Derivation c (productions c) ρ [.call .RegExpUnicodeEscapeSequence args]
        (prefixInput high low tail) tail, recursivelyOrdered d) ∧
    ¬ Priority.eligible c ⟨.RegExpUnicodeEscapeSequence,bindArgs c ρ args,
      prefixInput high low tail,rulesRegExpUnicodeEscapeSequence[1]⟩ := by
  intro args
  have active : bindArgs c ρ args .UnicodeMode = true := rfl
  refine ⟨paired active hi lo tail,fun h => ?_⟩
  have eq := (nearest active hi lo tail _).mp h
  cases eq

end Checks.GrammarSummary
