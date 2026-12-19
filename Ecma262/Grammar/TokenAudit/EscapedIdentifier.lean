module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Early

@[expose] public section

namespace Ecma262.Grammar.TokenAudit
open EscapedName

/-- The complete path agrees with the raw fast path wherever the latter
returns a token. The two certificates may use different derivations. -/
theorem fullIdentifierFast_agrees {c : Config} {g : Goal} {src chunk rest : Source}
    (raw : (identifierFast c g src).bind Chart.Lexeme.split? = some (chunk,rest)) :
    (fullIdentifierFast c g src).bind Chart.Lexeme.split? = some (chunk,rest) := by
  obtain ⟨lex,hit,split⟩ := Option.bind_eq_some_iff.mp raw
  have step := (lex.split_iff chunk rest).mp split
  obtain ⟨_,_,other,keep,_⟩ := identifierFast_found hit
  have retained : ¬trivia c src rest := by rw [(step.unique other).2];exact keep
  have member := (token_iff retained).mp step.recognized
  apply fullIdentifierFast_split.mpr
  refine ⟨step,?_⟩
  cases src with
  | nil => contradiction
  | cons x xs =>
    rw [identifierFast] at hit
    split at hit
    · rename_i eq
      subst x
      obtain ⟨n,mem,read⟩ := member
      have all : ∀ goal, (common ++ extra goal).all
          (fun n => n == .PrivateIdentifier || TriviaAudit.nonHash.contains n) = true := by
        intro goal; cases goal <;> rfl
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (all g) n mem) with eq|bad
      · exact .inr (by rwa [←beq_iff_eq.mp eq])
      · exact (ParseFailure.Closed.noLexical (TriviaAudit.hashClosed c)
          (List.contains_iff_mem.mp bad) read).elim
    · have ok : identifierCharAllowed true x := by
        rw [← RawName.allowed_eq]
        have yes {α : Type} {a : α} {b : Bool} {choice : b = true → Option α}
            (answer : (if h : b then choice h else none) = some a) : b = true := by
          split at answer
          · assumption
          · contradiction
        exact yes (b := RawName.allowed true x) hit
      exact .inl ((RawName.only ok).mp step.recognized)

/-- A digit or surrogate escape is lexically recognized at the start.
A braced escape above the code point range is a lexical mismatch.
The raw text survives mixed fixed-width and braced escapes. -/
theorem fullIdentifierFast_examples (c : Config) (g : Goal) :
    (fullIdentifierFast c g [92,117,48,48,51,48,32]).bind Chart.Lexeme.split? =
      some ([92,117,48,48,51,48],[32]) ∧
    (fullIdentifierFast c g [92,117,68,56,48,48]).bind Chart.Lexeme.split? =
      some ([92,117,68,56,48,48],[]) ∧
    (fullIdentifierFast c g [35,92,117,123,48,48,49,48,52,48,48,125,120,
        92,117,48,48,51,48,59]).bind Chart.Lexeme.split? =
      some ([35,92,117,123,48,48,49,48,52,48,48,125,120,92,117,48,48,51,48],[59]) ∧
    fullIdentifierFast c g [92,117,123,49,49,48,48,48,48,125] = none ∧
    fullIdentifierFast c g [35,92,117,123,125] = none ∧
    (fullIdentifierFast c g [120,92,117,123,125]).bind Chart.Lexeme.split? =
      some ([120],[92,117,123,125]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Isolated one-escape token, with no assumption that the code point
could have appeared unescaped. The fast scanner and the token check
therefore distinguish invalid initial characters from malformed syntax. -/
theorem fullIdentifierFast_single (c : Config) (g : Goal) (ds : Source) (p : CodePoint)
    (size : width true 92 ds = some ds.length)
    (value : unicodeEscape (ds.map Fin.val) = some p) :
    (fullIdentifierFast c g (92::ds)).bind Chart.Lexeme.split? = some (92::ds,[]) ∧
    ∃ d : Parse c .IdentifierName [] (input (92::ds)),
      IdentifierNames.codePoints (root d) = some [p] ∧ ∀ strict moduleGoal json,
        ExpressionErrors.checkPrimary strict moduleGoal json
          (.token .IdentifierName ⟨92::ds,false,[]⟩ [root d]) = .ok () ↔
          identifierCharAllowed true p := by
  obtain ⟨part,rest,parts,len,read⟩ := width_exact size c
  have last : rest = [] := by
    have eq := congrArg List.length parts
    rw [List.length_append] at eq
    exact List.length_eq_zero_iff.mp (by omega)
  subst rest
  rw [List.append_nil] at parts
  subst part
  have first := (read []).mpr rfl
  constructor
  · have result : start 92 ds = some (1+ds.length,[]) := by
      rw [start,size,Option.map_some]
      have k := consume (i := 1) (src := []) ds
      rw [List.append_nil] at k
      rw [k];rfl
    have ⟨step,_,name⟩ := plain result c g
    rw [Nat.add_comm,←List.length_cons (a := (92 : CodePoint)),List.take_length] at step
    exact fullIdentifierFast_split.mpr ⟨step,name⟩
  · have lex := (EscapedName.escaped true).mp first
    obtain ⟨digits,point,form,matchP,mv⟩ := LexicalAudit.unicodeEscape_value lex
      (chunk := ds) (List.append_nil _).symm
    obtain rfl := Option.some.inj (value.symm.trans matchP)
    obtain ⟨d⟩ := first
    change Derivation c (productions c) _ [.call .IdentifierStart []] (input (92::ds)) [] at d
    generalize srcEq : input (92::ds) = ts at d
    cases d with
    | @call _ row _ _ part _ _ _ m en sub test done =>
      cases done
      let parent : Parse c .IdentifierName [] (part ++ []) :=
        .call (part := part) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp)
          (.call m en sub test .done) rfl .done
      have meaning : IdentifierNames.Decodes c (root parent) [p] := by
        apply IdentifierNames.Decodes.first
        rw [List.append_nil] at srcEq
        rw [←srcEq,Notation.spelling_input]
        exact .escape (chunk := ds) (suffix := []) (by rw [List.append_nil];exact lex) form value mv
      refine ⟨parent,meaning.raw,fun s m j => ?_⟩
      rw [meaning.check_iff]
      simp [IdentifierNames.Allowed]

/-- The lexical token `\u0030` is retained, but as a whole name it
violates the first-character rule for every strictness and module mode. -/
theorem fullIdentifierFast_digit (c : Config) (g : Goal) :
    (fullIdentifierFast c g [92,117,48,48,51,48]).bind Chart.Lexeme.split? =
      some ([92,117,48,48,51,48],[]) ∧
    ∃ d : Parse c .IdentifierName [] (input [92,117,48,48,51,48]),
      IdentifierNames.codePoints (root d) = some [48] ∧ ∀ strict moduleGoal json,
        ExpressionErrors.checkPrimary strict moduleGoal json
          (.token .IdentifierName ⟨[92,117,48,48,51,48],false,[]⟩ [root d]) = .error .syntaxError := by
  obtain ⟨step,d,raw,_⟩ := fullIdentifierFast_single c g [117,48,48,51,48] 48 rfl rfl
  have meaning := (IdentifierNames.codePoints_iff d [48]).mp raw
  refine ⟨step,d,raw,fun _ _ _ => ?_⟩
  rw [meaning.reject_iff]
  exact fun ok => Bool.false_ne_true (show false = true from ok.1)

end Ecma262.Grammar.TokenAudit
