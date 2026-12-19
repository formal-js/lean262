module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Isolate
public import Ecma262.Grammar.TokenAudit.Identifiers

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

open IdentifierNames
open scoped Classical

variable {t : Token}

/-- The scanner's boundary is a certificate for exactly the input text
of the nested lexical parse, independent of leading trivia. -/
theorem ordinary_parse
    (hit : (fullIdentifierFast c g src).bind Chart.Lexeme.split? = some (t.text,rest))
    (ordinary : t.text.head? ≠ some 35) :
    Nonempty (Parse c .IdentifierName [] (input t.text)) := by
  rcases (split_parse.mp hit).2 with yes|priv
  · exact yes
  · obtain ⟨d⟩ := priv
    obtain ⟨_,_,eq,_⟩ := private_name d
    exact (ordinary (by rw [eq];rfl)).elim

theorem private_parse
    (hit : (fullIdentifierFast c g src).bind Chart.Lexeme.split? = some (t.text,rest))
    (priv : t.text.head? = some 35) :
    Nonempty (Parse c .PrivateIdentifier [] (input t.text)) := by
  rcases (split_parse.mp hit).2 with name|yes
  · have read := (token_iff_parse (rest := []) (.inl rfl)).mpr name
    obtain ⟨xs,eq⟩ := List.head?_eq_some_iff.mp priv
    rw [List.append_nil,eq] at read
    exact (ParseFailure.Closed.noLexical (TriviaAudit.hashClosed c) (by decide) read).elim
  · exact yes

/-- An escaped ordinary name is a retained token regardless of the
downstream checks on decoded characters, reserved words and StringValue. -/
theorem escaped_role
    (hit : (fullIdentifierFast c g src).bind Chart.Lexeme.split? = some (t.text,rest))
    (ordinary : t.text.head? ≠ some 35) (esc : 92 ∈ t.text.map Fin.val)
    (role : nt ∈ roles) (args : List Argument) :
    ∃ (sub : Parse c .IdentifierName [] (input t.text)) (ps : Source)
      (d : Parse c nt args [t]), codePoints (root sub) = some ps ∧
      ∀ strict moduleGoal json,
        (ExpressionErrors.checkPrimary strict moduleGoal json
          (.token .IdentifierName t [root sub]) = .ok () ↔ Allowed ps) ∧
        (ExpressionErrors.checkPrimary strict moduleGoal json (root d) = .ok () ↔
          Allowed ps ∧ Permitted nt (bindArgs c (fun _ => false) args)
            strict moduleGoal (ps.map Fin.val) ∧ (ps.flatMap UTF16.encode).length < 2^53) := by
  obtain ⟨sub⟩ := ordinary_parse hit ordinary
  obtain ⟨ps,meaning⟩ := decoded sub
  obtain ⟨d,checks⟩ := TokenAudit.escaped role args sub esc meaning
  exact ⟨sub,ps,d,meaning.raw,fun s m j => ⟨meaning.check_iff t s m j,checks s m j⟩⟩

/-- The private name's leading hash contributes to StringValue, while
the IdentifierStartChar check still applies to the first point after it. -/
theorem private_checked
    (hit : (fullIdentifierFast c g src).bind Chart.Lexeme.split? = some (t.text,rest))
    (priv : t.text.head? = some 35) :
    ∃ (d : Parse c .PrivateIdentifier [] (input t.text)) (ys : Source)
      (sub : Parse c .IdentifierName [] (input ys)) (ps : Source),
      t.text = 35::ys ∧ codePoints (root sub) = some ps ∧
      ∀ strict moduleGoal json,
        ExpressionErrors.checkPrimary strict moduleGoal json (.token .PrivateIdentifier t [root d]) =
          if Allowed ps then
            if (ps.flatMap UTF16.encode).length + 1 < 2^53 then .ok () else .error .stringLimit
          else .error .syntaxError := by
  obtain ⟨d⟩ := private_parse hit priv
  obtain ⟨ys,sub,shape,eq⟩ := private_name d
  obtain ⟨ps,meaning⟩ := decoded sub
  refine ⟨d,ys,sub,ps,shape,meaning.raw,fun strict moduleGoal json => ?_⟩
  by_cases valid : Allowed ps
  · have pts := (meaning.result _).mpr ⟨rfl,valid⟩
    rw [pts] at eq
    simp [ExpressionErrors.checkPrimary,Ecma262.Grammar.identifierCodePoints_private,eq,fromUnits,valid,show (UTF16.encode 35).length = 1 from rfl,Nat.add_comm]
    split <;> rfl
  · rw [meaning.error.mpr valid] at eq
    simp [ExpressionErrors.checkPrimary,Ecma262.Grammar.identifierCodePoints_private,eq,valid];rfl

end Ecma262.Grammar.TokenAudit.EscapedName
