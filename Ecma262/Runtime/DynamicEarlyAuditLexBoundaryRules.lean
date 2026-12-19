module

public import Ecma262.Grammar.Lexing

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/-- All lexical nonterminals up to the syntactic grammar, together
with the Annex B extensions for HTML-like comments. -/
def category (nt : NT) : Bool :=
  decide (nt.ctorIdx ≤ NT.CodePoint.ctorIdx ∨
    (NT.FirstCommentLine.ctorIdx ≤ nt.ctorIdx ∧
      nt.ctorIdx ≤ NT.SingleLineDelimitedCommentSequence.ctorIdx))

/-- These nonterminals can inspect a character at the very end of
their own match. Inside an input element they occur only when at
least one more source character is required in the same element. -/
def protectedEnd : NT → Bool
  | .LineTerminatorSequence | .LineContinuation
  | .DoubleStringCharacters | .SingleStringCharacters
  | .DoubleStringCharacter | .SingleStringCharacter
  | .EscapeSequence | .LegacyOctalEscapeSequence
  | .TemplateCharacters | .TemplateCharacter
  | .NotEscapeSequence | .TemplateEscapeSequence => true
  | _ => false

/-- In particular, the HTML close comment following the line terminator
sequence in Annex B contains the mandatory three-character end marker. -/
def required : Atom → Bool
  | .chars (_::_) | .call .HTMLCloseComment _ => true
  | _ => false

def test (guarded : Bool) : List Look → Bool
  | [.word options] => guarded || options == DecimalDigit
  | _ => false

def checked (guarded : Bool) : Atom → Bool
  | .call nt _ => category nt && (!protectedEnd nt || guarded)
  | .chars _ | .char _ => true
  | .look _ choices => choices.all (test guarded)
  | .opt a => checked guarded a
  | _ => false

def valid (guarded : Bool) : List Atom → Bool
  | [] => true
  | a :: more => checked (guarded || more.any required) a && valid guarded more

def certificate (c : Config) :=
  (List.range (NT.ClassControlLetter.ctorIdx+1)).all fun i =>
    let k := NT.ofNat i
    !category k || (productions c k).all fun r => valid (protectedEnd k) r.rhs

theorem covers (c : Config) : certificate c = true := by
  rcases c with ⟨_|_,_|_,s,u,n,k⟩ <;> rfl

theorem checked_rule {nt : NT} {c : Config} (lex : category nt)
    (member : r ∈ productions c nt) : valid (protectedEnd nt) r.rhs = true := by
  have bound : nt.ctorIdx < NT.ClassControlLetter.ctorIdx+1 := by cases nt <;> decide
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  have ok := List.all_eq_true.mp (covers c) _ (List.mem_range.mpr bound)
  dsimp only at ok
  rw [eq,lex] at ok
  exact List.all_eq_true.mp ok _ member

variable {c : Config} {ρ : Env} {body : List Atom} {start finish : Stream}

theorem positive (d : Derivation c (productions c) ρ body start finish)
    (req : body.any required = true) : finish.length < start.length := by
  induction d with
  | done => contradiction
  | @chars text _ _ _ _ ps eq next ih =>
    obtain ⟨xs,suffix⟩ := next.suffix
    cases ps
    · cases eq; exact ih req
    · rw [suffix,List.length_append,List.length_append]
      simp [input]; omega
  | char _ next _ | word _ next _ | token _ next _ _ =>
    obtain ⟨_,suffix⟩ := next.suffix
    rw [suffix,List.length_cons,List.length_append]; omega
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih req
  | take _ ih =>
    apply ih
    exact Bool.or_eq_true_iff.mpr (.inr req)
  | @call nt r _ args part ts _ _ member _ sub _ next inner later =>
    rw [List.length_append]
    rcases Bool.or_eq_true_iff.mp req with head|tail
    · have tag : nt = .HTMLCloseComment := by cases nt <;> first | contradiction | rfl
      subst nt
      have hit : r ∈ rulesHTMLCloseComment := by
        rw [productions] at member
        split at member
        · exact member
        · contradiction
      cases List.mem_singleton.mp hit
      have yes := inner rfl
      obtain ⟨_,suffix⟩ := next.suffix
      rw [List.length_append] at yes
      have size := congrArg List.length suffix
      rw [List.length_append] at size
      omega
    · exact Nat.lt_of_lt_of_le (later tail) (Nat.le_add_left ..)

end Ecma262.Runtime.DynamicEarlyAudit.LexBoundary
