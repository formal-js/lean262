import Ecma262.Grammar.Chart.AllParses

namespace Checks.ChartLexicalTotal
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart

theorem endpoints (c : Config) (ρ : Env) (nt : NT) (args : List Argument)
    (ts rest : Grammar.Stream) (n : Nat) :
    (∃ a ∈ (totalRows c n ⟨nt,bindArgs c ρ args,ts⟩).val, a.rest = rest) ↔
      Derives c ρ [.call nt args] ts rest := by
  constructor
  · rintro ⟨a,_,rfl⟩
    exact ⟨a.prepend .done⟩
  · rintro ⟨d⟩
    exact (totalRows c n _).property ρ nt args ts rest rfl d

/-- The independent evaluator and the verified chart are interchangeable
for arbitrary nonterminal endpoints. Either may choose a different tree. -/
theorem fallback_endpoints (c : Config) (ρ : Env) (nt : NT) (args : List Argument)
    (ts rest : Grammar.Stream) (n : Nat) :
    (∃ a ∈ (LexicalTotal.rows c ⟨nt,bindArgs c ρ args,ts⟩).val, a.rest = rest) ↔
      ∃ a ∈ (totalRows c n ⟨nt,bindArgs c ρ args,ts⟩).val, a.rest = rest := by
  rw [endpoints]
  constructor
  · rintro ⟨a,_,rfl⟩
    exact ⟨a.prepend .done⟩
  · rintro ⟨d⟩
    exact (LexicalTotal.rows c _).property ρ nt args ts rest rfl d

theorem all_trees (c : Config) (nt : NT) (args : List Argument)
    (ts : Grammar.Stream) (n : Nat) (P : Parse c nt args ts → Prop) :
    (∃ d ∈ (totalParses c nt args ts n).val, P d) ↔ ∃ d, P d :=
  ⟨fun ⟨d,_,h⟩ => ⟨d,h⟩,fun ⟨d,h⟩ => ⟨d,(totalParses c nt args ts n).property d,h⟩⟩

theorem none_iff (c : Config) (nt : NT) (args : List Argument)
    (ts : Grammar.Stream) (n : Nat) :
    (totalParse c nt args ts n).val = none ↔ ¬ Nonempty (Parse c nt args ts) := by
  refine Iff.trans ?_ (not_congr (totalParse c nt args ts n).property)
  cases (totalParse c nt args ts n).val <;> simp

theorem recognition_agrees (c : Config) (nt : NT) (args : List Argument)
    (ts : Grammar.Stream) (n k : Nat) :
    (totalParse c nt args ts n).val = none ↔ (totalParses c nt args ts k).val = [] := by
  rw [none_iff]
  constructor
  · intro no
    cases eq : (totalParses c nt args ts k).val with
    | nil => rfl
    | cons d _ => exact (no ⟨d⟩).elim
  · rintro eq ⟨d⟩
    have h := (totalParses c nt args ts k).property d
    rw [eq] at h
    contradiction

theorem same_longest (c : Config) (g : Goal) (src : Source) (n k : Nat) :
    (totalLongest c g src n).split? = (totalLongest c g src k).split? := by
  apply Option.ext
  rintro ⟨chunk,rest⟩
  exact (Lexeme.split_iff _ chunk rest).trans (Lexeme.split_iff _ chunk rest).symm

theorem same_tokens (c : Config) (gs : Contexts) (src : Source) (n k : Nat) :
    (totalScan c gs src n).tokens? = (totalScan c gs src k).tokens? := by
  apply Option.ext
  intro ts
  exact (Scanned.tokens_iff _ ts).trans (Scanned.tokens_iff _ ts).symm

-- Force the independent height-bounded evaluator on recursive grammar,
-- empty productions, syntactic token children and an unpaired surrogate.
private def remaining (nt : NT) (ps : Source) : List Nat :=
  (LexicalTotal.rows {} ⟨nt,fun _ => false,input ps⟩).val.map fun r => r.rest.length

#guard remaining .IdentifierName [120,121] == [1,0]
#guard remaining .DecimalDigits [49,50,51] == [2,1,0]
#guard remaining .Pattern [] == [0]
#guard remaining .Literal [49] == [0]
#guard remaining .StringLiteral [34,0xd800,34] == [0]
#guard remaining .ClassSetCharacter [97] == [0]
-- Exhaust the initial optimized work list. The retry and exhaustive
-- evaluator must still agree with the original endpoint predicates.
#guard (totalParse {} .Script [] (input [49,43,50,59]) 0).val.isSome
#guard (totalLongest {} .div [49,120] 0).split?.isNone
#guard (totalLongest {} .div [97,98,59] 0).split? == some ([97,98],[59])
#guard (totalScan {} [(false,false),(false,false)] [97,59] 0).tokens?.isSome

-- A fixed span can have several raw grammar derivations. Subsequent
-- priority and early-error decisions must still inspect those trees.
#guard (totalParses {annexB := true} .Pattern [] (input [97,123,50,125])).val.length == 3
#guard (totalParses {annexB := true} .Pattern [] (input [92,98])).val.length == 2
#guard (totalParses {} .Script [] (input [49,59])).val.length == 1
#guard (totalParses {} .NativeFunction [] []).val.isEmpty
#guard (totalParse {} .Literal [] (input [49]) 0).val.isSome
#guard (totalParse {} .Literal [] (input [47]) 0).val.isNone

end Checks.ChartLexicalTotal
