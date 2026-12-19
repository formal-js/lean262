module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Lexeme

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.EscapedName
open LexicalAudit RawName
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

/-- The generated closure of the two lexical names has no lookahead,
token references, line constraints or optional symbols. In particular a
following code point cannot affect the validity of the isolated token. -/
private def reachable : List NT :=
  [.IdentifierName,.PrivateIdentifier,.IdentifierStart,.IdentifierStartChar,.IdentifierPart,
   .IdentifierPartChar,.UnicodeIDStart,.UnicodeIDContinue,.UnicodeEscapeSequence,.Hex4Digits,
   .CodePoint,.HexDigits,.HexDigit,.NumericLiteralSeparator]

private def localAtom : Atom → Bool
  | .call n _ => reachable.contains n
  | .chars _ | .char _ => true
  | _ => false

private theorem closed (c : Config) :
    reachable.all (fun n => (productions c n).all fun row => row.rhs.all localAtom) = true := rfl

private def Gives (c : Config) (env : Env) (body : List Atom) (ts last : Stream) (xs : List Node) :=
  ∃ d : Derivation c (productions c) env body ts last, d.forest = xs

private theorem changeTail {env : Env} {body : List Atom} {ts last : Stream}
    (d : Derivation c (productions c) env body ts last)
    (ok : body.all localAtom) (extra : Stream) :
    Gives c env body (d.forest.flatMap Node.span ++ extra) extra d.forest := by
  induction d generalizing extra with
  | done => exact ⟨.done,rfl⟩
  | chars h _ ih =>
    obtain ⟨next,eq⟩ := ih (Bool.and_eq_true_iff.mp ok).2 extra
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    exact ⟨.chars h next,congrArg (_ :: ·) eq⟩
  | char h _ ih =>
    obtain ⟨next,eq⟩ := ih (Bool.and_eq_true_iff.mp ok).2 extra
    exact ⟨.char h next,congrArg (_ :: ·) eq⟩
  | @call nt r _ _ part ts _ _ rule enabled sub check more ih tail =>
    obtain ⟨inside,others⟩ := Bool.and_eq_true_iff.mp ok
    have mem : nt ∈ reachable := List.contains_iff_mem.mp inside
    have row := List.all_eq_true.mp (List.all_eq_true.mp (closed c) _ mem) _ rule
    have first := ih row (more.forest.flatMap Node.span ++ extra)
    rw [show sub.forest.flatMap Node.span = part from List.append_cancel_right sub.forest_span] at first
    obtain ⟨body,bodyEq⟩ := first
    obtain ⟨next,nextEq⟩ := tail others extra
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.append_assoc]
    exact ⟨.call rule enabled body check next,by simp only [Derivation.forest,bodyEq,nextEq]⟩
  | _ => contradiction

theorem token_iff_parse (kind : nt = .IdentifierName ∨ nt = .PrivateIdentifier) :
    lexical c nt (chunk ++ rest) rest ↔ Nonempty (Parse c nt [] (input chunk)) := by
  have yes : [.call nt []].all localAtom = true := by rcases kind with rfl|rfl <;> rfl
  constructor
  · rintro ⟨d⟩
    have ext := changeTail d yes []
    have shape : d.forest.flatMap Node.span = input chunk :=
      List.append_cancel_right (d.forest_span.trans List.map_append)
    rw [shape,List.append_nil] at ext
    obtain ⟨d',_⟩ := ext
    exact ⟨d'⟩
  · rintro ⟨d⟩
    have ext := changeTail d yes (input rest)
    have shape : d.forest.flatMap Node.span = input chunk := by simpa using d.forest_span
    rw [shape,←show input (chunk ++ rest) = input chunk ++ input rest from List.map_append] at ext
    obtain ⟨d',_⟩ := ext
    exact ⟨d'⟩

theorem split_parse :
    (fullIdentifierFast c g src).bind Chart.Lexeme.split? = some (chunk,rest) ↔
    Longest c g src chunk rest ∧
    (Nonempty (Parse c .IdentifierName [] (input chunk)) ∨
     Nonempty (Parse c .PrivateIdentifier [] (input chunk))) := by
  rw [fullIdentifierFast_split]
  apply and_congr_right
  intro step
  rw [step.parts,IsName,token_iff_parse (.inl rfl),token_iff_parse (.inr rfl)]

end Ecma262.Grammar.TokenAudit.EscapedName
