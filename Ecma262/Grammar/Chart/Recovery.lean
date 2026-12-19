module

public import Ecma262.Grammar.Chart.Source

@[expose] public section

namespace Ecma262.Grammar.Chart.Recovery
open ASI

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

/-- Shortest syntactic suffix seen in any request or reply. This is
only a search hint. A chart can also explore abandoned alternatives,
and lexical queries measure characters instead of syntactic tokens. -/
def remaining (chart : State c) (n : Nat) :=
  chart.table.fold (fun best q bucket =>
    if LexicalAudit.syntactic q.nt then
      bucket.answers.foldl (fun a reply => min a reply.rest.length) (min best q.src.length)
    else best) n

/-- Retry the most recent candidate up to the parser's estimated stop.
The chart counts virtual semicolons. The scan counts original tokens.
Only append insertions, so all decisions before this point are stable. -/
def propose (tokens : Stream) (stops : List Nat) (reached : Nat) : Option Nat :=
  let low := stops.head?.map (· + 1) |>.getD 0
  let high := reached - stops.length
  let choices := (List.range (min high tokens.length + 1)).reverse
  choices.find? fun i =>
    low ≤ i && (InsertionStrategy.guided i (tokens.take i) tokens[i]?).contains true

def certify (fuel : Nat) (data : FastContextual c goal args src)
    (d : Parse c goal args data.tokens) : Option (Reading c goal args src) := do
  let .ok (.isTrue steps) := insertions (tests c goal args fuel) data.original data.marks d
    | none
  let .ok ⟨tree,refined⟩ := refineTree c (root d) fuel | none
  return ⟨restoreSpans data.marks tree,by
    obtain ⟨_,lex⟩ := data.lexed
    exact .parsed lex d steps refined⟩

/-- Every retry re-lexes the original source, including all lexical-goal
changes after virtual semicolons. Only a complete derivation with its
own ASI roles and supplemental parses can escape this search. -/
def attempt (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Nat → List Nat → Option (Reading c goal args src)
  | 0, _ => none
  | retries+1, stops => do
    let plan : InsertionStrategy := fun i _ _ => [stops.contains i]
    let .ok (some data) := searchContextualFast (lookup c fuel) (selectContext c goal args syn fuel)
      src (fun a => .ok (some a)) plan (rejectOracle syn (tests c goal args fuel)) | none
    let q := Query.mk goal (bindArgs c (fun _ => false) args) data.tokens
    let .ok chart := fill c fuel {pending := [.ask q (fun _ => [])]} | none
    let bucket ← chart.table.get? q
    match firstComplete (ρ := fun _ => false) (nt := goal) (args := args) (ts := data.tokens)
        bucket.answers with
    | .ok d => certify fuel data d
    | .error _ =>
      let reached := data.tokens.length - remaining chart data.tokens.length
      let next ← propose data.original stops reached
      attempt c goal args syn src fuel retries (next :: stops)

/-- The next trial always moves forward in the original token stream.
It never adds an out-of-range decision, including after an EOF retry. -/
theorem advances {tokens : Stream} {stops : List Nat} {i reached : Nat}
    (hit : propose tokens stops reached = some i) :
    i ≤ tokens.length ∧ i ≤ reached - stops.length ∧
    (∀ previous, stops.head? = some previous → previous < i) ∧
    true ∈ InsertionStrategy.guided i (tokens.take i) tokens[i]? := by
  unfold propose at hit
  have bound := List.mem_of_find?_eq_some hit
  simp only [List.mem_reverse,List.mem_range,Nat.lt_succ_iff] at bound
  have yes := List.find?_some hit
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.contains_iff_mem] at yes
  refine ⟨Nat.le_trans bound (Nat.min_le_right _ _),Nat.le_trans bound (Nat.min_le_left _ _),?_,yes.2⟩
  intro prev last
  have forward := yes.1
  rw [last] at forward
  exact forward

/-- Even when the chart suggests an incorrect position, a failure of
the primary grammar excludes a positive result for every retry budget. -/
theorem excludes (no : ParseFailure c goal args src)
    (syn : LexicalAudit.syntactic goal = true) (fuel retries : Nat) (stops : List Nat) :
    attempt c goal args syn src fuel retries stops = none := by
  cases attempt c goal args syn src fuel retries stops with
  | none => rfl
  | some hit => exact False.elim (hit.property.derivation.excludes_failure no)

end Ecma262.Grammar.Chart.Recovery
