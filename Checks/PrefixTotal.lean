import Ecma262.Grammar.Chart.Prefix.Total
import Checks.ASI

namespace Checks.PrefixTotal
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart
open Ecma262.Grammar.ASI
open Checks.ASI (debuggerStmt debuggerToken cont nextYield forTok lp rp forLoop header)

private def result {P : Prop} (x : Except Empty (Decidable P)) : Bool :=
  @decide P (unexceptional x)

private theorem exact_result {P : Prop} (x : Except Empty (Decidable P)) :
    result x = true ↔ P := by
  unfold result
  exact @decide_eq_true_iff _ (unexceptional x)

theorem paths {c : Config} (find : Lookup c Empty) (t : Token) (rest : Grammar.Stream)
    (test : Prefix.Filter) (x : Prefix.Point) :
    result (Prefix.totalQuery find t rest test x) = true ↔ Prefix.Path c t rest test x :=
  (exact_result _).trans Prefix.path_iff.symm

theorem no_path {c : Config} (find : Lookup c Empty) (t : Token) (rest : Grammar.Stream)
    (test : Prefix.Filter) (x : Prefix.Point) :
    result (Prefix.totalQuery find t rest test x) = false ↔ ¬Prefix.Path c t rest test x := by
  rw [← paths find, Bool.not_eq_true]

theorem independent (c : Config) (goal : NT) (args : List Argument) (before : Grammar.Stream)
    (t : Token) (rest : Grammar.Stream) (want : Option Bool) (test : Prefix.Filter)
    (n m : Nat) :
    result (totalAsk c goal args before t rest want test n) =
      result (totalAsk c goal args before t rest want test m) := by
  apply Bool.eq_iff_iff.mpr
  rw [exact_result,exact_result]

theorem restricted (n : Nat) (rest : Grammar.Stream) :
    result (Insertion.mustInsert (totalTests {} .ContinueStatement [] n) [cont] nextYield rest) =
      true :=
  (exact_result _).mpr (Checks.ASI.continue_cannot_skip rest)

theorem accepted (n : Nat) :
    result (insertions (totalTests {} .DebuggerStatement [] n) [debuggerToken]
      [false,true] debuggerStmt) = true := by
  apply (exact_result _).mpr
  exact Checks.ASI.debugger_insert

-- A direct graph query with arbitrarily nested optionals need not start
-- at a nonterminal. Check both a matching endpoint and a forbidden gap.
private def nested : Nat → Atom
  | 0 => .word [59]
  | n+1 => .opt (nested n)

private def optional (n : Nat) (gap : Option Bool) : Prefix.Point :=
  ⟨fun _ => false,.other,[nested n],[],gap⟩

private theorem nested_iff (n : Nat) (before : Grammar.Stream) (role : SemicolonRole) (gap : Bool) (kind : Option NT) :
    Reaches {} semi [] (fun _ => false) .other [nested n] before role gap kind ↔
      before = [] ∧ role = .other ∧ gap = false ∧ kind = none := by
  induction n with
  | zero =>
    rw [nested]
    constructor
    · intro h
      cases h with
      | word _ => exact ⟨rfl,rfl,rfl,rfl⟩
      | prior _ next => cases next
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      exact .word rfl
  | succ n ih =>
    rw [nested]
    constructor
    · intro h
      cases h with
      | take sub => exact ih.mp sub
      | prior _ next => cases next
    · exact fun yes => .take (ih.mpr yes)

private theorem nested_answer (n : Nat) (gap : Option Bool) :
    result (Prefix.totalQuery (totalLookup {} 0) semi [] (fun _ _ => true) (optional n gap)) =
      Prefix.permitsGap gap false := by
  apply Bool.eq_iff_iff.mpr
  rw [exact_result]
  simp [Prefix.Reached,optional,nested_iff]

#guard result (Prefix.totalQuery (totalLookup {} 0) semi [] (fun _ _ => true) (optional 6 none))
#guard !result (Prefix.totalQuery (totalLookup {} 0) semi [] (fun _ _ => true)
  (optional 6 (some true)))

-- AdditiveExpression has left recursion. A failed query must close all
-- the reachable cycles. A successful one can depend on a prior prefix.
#guard !result ((totalTests {} .AdditiveExpression [] 0).allowed [] semi [])
#guard result ((totalTests {} .AdditiveExpression [] 0).allowed (input [49,43]) ⟨[50],false,[]⟩ [])
#guard result ((totalTests {} .ContinueStatement [] 0).restricted [cont] nextYield [])
#guard result (Insertion.mustInsert (totalTests {} .ContinueStatement [] 0) [cont] nextYield [])
#guard result ((totalTests {} .ForStatement [] 0).atSemi [forTok,lp] [semi,rp,semi] .forSeparator)
#guard !result ((totalTests {} .ForStatement [] 0).atSemi [forTok,lp] [semi,rp,semi] .other)
#guard result ((totalTests {} .ForStatement []).atSemi [forTok,lp,semi,semi,rp] [] .emptyStatement)
#guard !result ((totalTests {} .DebuggerStatement [] 0).whole [debuggerToken])
#guard result ((totalTests {} .DebuggerStatement [] 0).whole [debuggerToken,semi])
#guard result (insertions (totalTests {} .DebuggerStatement [] 0) [debuggerToken]
  [false,true] debuggerStmt)
#guard result (insertions (totalTests {} .ForStatement []) header
  [false,false,false,false,false,false] forLoop)
#guard !result (insertions (totalTests {} .ForStatement []) [forTok,lp,semi,rp,semi]
  [false,false,true,false,false,false] forLoop)

end Checks.PrefixTotal
