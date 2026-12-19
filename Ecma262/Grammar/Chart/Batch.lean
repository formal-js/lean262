module

public import Ecma262.Grammar.Chart.Recovery

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Recovery
open ASI

/-- Lexical hints only. The candidate may be wrong, for example if a
right parenthesis ends a control header or the next word is an operator. -/
private def atomHead (t : Token) : Bool :=
  match t.text.head? with
  | none => false
  | some p => decide (48 ≤ p.val ∧ p.val ≤ 57 ∨ 65 ≤ p.val ∧ p.val ≤ 90 ∨
      97 ≤ p.val ∧ p.val ≤ 122 ∨ p.val = 36 ∨ p.val = 95 ∨ 128 ≤ p.val ∨
      p.val = 34 ∨ p.val = 39)

private def likely : Option Token → Bool
  | none => true
  | some t => t.text == [125] || (t.lineBefore && atomHead t)

private def collect : Stream → Nat → List Nat → List Nat
  | [], _, acc => acc
  | t :: ts, i, acc =>
    let closed := t.text == [41] || t.text == [93]
    let mark := (closed || (ts.head?.all (·.lineBefore) && atomHead t)) && likely ts.head?
    collect ts (i+1) (if mark then (i+1) :: acc else acc)

/-- Speculatively group likely ASI sites after atoms and closing
delimiters. Include the original chart's hint unchanged. All positions refer
to *original* token indices, including the position at end of input. -/
def batch (tokens : Stream) (first : Nat) : List Nat :=
  collect (tokens.drop first) first [first]

private theorem possible {next : Option Token} (guess : likely next = true)
    (j : Nat) (before : Stream) : true ∈ InsertionStrategy.guided j before next := by
  cases next with
  | none => simp [InsertionStrategy.guided]
  | some t =>
    simp only [likely,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at guess
    rcases guess with brace|⟨line,_⟩
    · simp [InsertionStrategy.guided,brace]
    · simp [InsertionStrategy.guided,line]

private def Sites (tokens : Stream) (first i : Nat) (acc : List Nat) : Prop :=
  first ∈ acc ∧ acc.Pairwise (· > ·) ∧ ∀ j ∈ acc,
    first ≤ j ∧ j ≤ i ∧ true ∈ InsertionStrategy.guided j (tokens.take j) tokens[j]?

private theorem collect_sites {tokens : Stream} {first i : Nat} {acc : List Nat}
    (ts : Stream) (tail : tokens.drop i = ts)
    (safe : Sites tokens first i acc) :
    Sites tokens first (i+ts.length) (collect ts i acc) := by
  induction ts generalizing i acc with
  | nil => exact safe
  | cons t ts ih =>
    have rest : tokens.drop (i+1) = ts := by
      rw [← List.drop_drop,tail]; rfl
    rw [List.length_cons,show i+(ts.length+1) = i+1+ts.length by omega,collect]
    apply ih rest
    obtain ⟨mem,ordered,previous⟩ := safe
    have lift : ∀ j ∈ acc, first ≤ j ∧ j ≤ i+1 ∧
        true ∈ InsertionStrategy.guided j (tokens.take j) tokens[j]? := by
      intro j h
      obtain ⟨lo,hi,yes⟩ := previous j h
      exact ⟨lo,hi.step,yes⟩
    split
    · rename_i mark
      refine ⟨.tail _ mem,List.pairwise_cons.mpr ⟨?_,ordered⟩,?_⟩
      · exact fun j h => Nat.lt_succ_of_le (previous j h).2.1
      · intro j h
        rcases List.mem_cons.mp h with rfl | h
        · have see : tokens[i+1]? = ts.head? := by
            rw [← rest,List.head?_drop]
          rw [see]
          exact ⟨(previous first mem).2.1.step,Nat.le_refl _,
            possible (Bool.and_eq_true_iff.mp mark).2 _ _⟩
        · exact lift j h
    · exact ⟨mem,ordered,lift⟩

/-- The batch is a decreasing list of distinct original positions. Every
position is admitted by the usual guided search, with EOF as the upper
bound. This says nothing about legality until the complete retry succeeds. -/
theorem batch_sites {tokens : Stream} {first reached : Nat}
    (hint : propose tokens [] reached = some first) :
    first ∈ batch tokens first ∧ (batch tokens first).Pairwise (· > ·) ∧
      ∀ j ∈ batch tokens first, first ≤ j ∧ j ≤ tokens.length ∧
        true ∈ InsertionStrategy.guided j (tokens.take j) tokens[j]? := by
  obtain ⟨bound,_,_,allowed⟩ := advances hint
  have start : Sites tokens first first [first] := by simp [Sites,allowed]
  have h := collect_sites _ rfl start
  rw [List.length_drop,Nat.add_sub_of_le bound] at h
  exact h

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}
  {syn : LexicalAudit.syntactic goal = true} {fuel first retries : Nat} {tokens : Stream}

/-- Keep every result of the original retries. On failure, try one
additional mask for long runs before falling back to guided search.
The mask is a prediction only. Run the full contextual scan again and
validate the whole derivation, ASI roles and refinements. -/
def retry (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel retries : Nat)
    (tokens : Stream) (first : Nat) : Option (Reading c goal args src) :=
  match attempt c goal args syn src fuel retries [first] with
  | some hit => some hit
  | none =>
    let stops := batch tokens first
    if stops.length > retries then attempt c goal args syn src fuel 1 stops else none

theorem retry_preserves {hit : Reading c goal args src}
    (original : attempt c goal args syn src fuel retries [first] = some hit) :
    retry c goal args syn src fuel retries tokens first = some hit := by
  rw [retry,original]

theorem retry_excludes (no : ParseFailure c goal args src) :
    retry c goal args syn src fuel retries tokens first = none := by
  simp only [retry,excludes no]
  split <;> rfl

end Ecma262.Grammar.Chart.Recovery
