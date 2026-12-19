module

public import Ecma262.Grammar.IdentifierNames.Replacement
public import Ecma262.Grammar.IdentifierNames.Private
public import Ecma262.Grammar.ExpressionErrors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierNames

/-- IdentifierCodePoints before checking the escape early errors.
A lexical escape for a digit in the initial position, for example,
still contributes its numeric code point to this operation. -/
def codePoints (name : Node) : Option Source :=
  name.fold fun node below => do
    match node with
    | .production .IdentifierStart .. | .production .IdentifierPart .. =>
      return [← identifierCodePoint node.text]
    | _ => return (← below.mapM id).flatten

variable {c : Config} {n : Node} {ps : Source}

theorem Decodes.raw (d : Decodes c n ps) : codePoints n = some ps := by
  induction d with
  | @first ts p _ _ _ _ one =>
    change (do return (← [do return [← identifierCodePoint (spelling ts)]].mapM id).flatten :
      Option Source) = _
    rw [one.point]
    rfl
  | @more n ps ts p _ _ _ _ _ one ih =>
    change (do return (← [codePoints n,do return [← identifierCodePoint (spelling ts)]].mapM id).flatten :
      Option Source) = _
    rw [one.point,ih]
    simp

theorem codePoints_iff (d : Parse c .IdentifierName [] (input xs)) (ps : Source) :
    codePoints (root d) = some ps ↔ Decodes c (root d) ps := by
  refine ⟨fun ok => ?_,Decodes.raw⟩
  obtain ⟨qs,meaning⟩ := decoded d
  cases Option.some.inj (ok.symm.trans meaning.raw)
  exact meaning

theorem codePoints_total (d : Parse c .IdentifierName [] (input xs)) :
    ∃ ps, codePoints (root d) = some ps := by
  obtain ⟨ps,ok⟩ := decoded d
  exact ⟨ps,ok.raw⟩

/-- The primary token check, for any enclosing strictness or module
mode, rejects exactly the unescaped code points that cannot appear in
the same position. No String conversion is needed to check this. -/
private theorem check (n : Node) (t : Token) (strict moduleGoal json : Bool) :
    ExpressionErrors.checkPrimary strict moduleGoal json (.token .IdentifierName t [n]) =
      if (identifierCodePoints n).isSome then .ok () else .error .syntaxError := by
  simp only [ExpressionErrors.checkPrimary,token_points]
  cases identifierCodePoints n <;> rfl

theorem Decodes.check_iff (meaning : Decodes c n ps) (t : Token) (strict moduleGoal json : Bool) :
    ExpressionErrors.checkPrimary strict moduleGoal json (.token .IdentifierName t [n]) = .ok () ↔
      Allowed ps := by
  rw [check]
  cases h : identifierCodePoints n with
  | none => simp [meaning.error.mp h]
  | some qs => simp [((meaning.result qs).mp h).2]

theorem Decodes.reject_iff (meaning : Decodes c n ps) (t : Token) (strict moduleGoal json : Bool) :
    ExpressionErrors.checkPrimary strict moduleGoal json (.token .IdentifierName t [n]) =
      .error .syntaxError ↔ ¬ Allowed ps := by
  rw [check,← meaning.error]
  cases identifierCodePoints n <;> simp

theorem Decodes.representable (meaning : Decodes c n ps) :
    (∃ s, identifierStringValue n = some s) ↔
      Allowed ps ∧ (ps.flatMap UTF16.encode).length < 2^53 := by
  constructor
  · rintro ⟨s,h⟩
    cases eq : identifierCodePoints n with
    | none => simp [identifierStringValue,eq] at h
    | some qs =>
      obtain ⟨rfl,ok⟩ := (meaning.result _).mp eq
      exact ⟨ok,(string_iff eq).mp h ▸ s.property⟩
  · rintro ⟨ok,small⟩
    exact ⟨⟨_,small⟩,(string_iff ((meaning.result ps).mpr ⟨rfl,ok⟩)).mpr rfl⟩

/-- Equality on the full decoded sequences. The right-hand side keeps
the distinction between two unrepresentable names, even when both
StringValue projections are unavailable. -/
theorem decoded_equality {d : Parse c .IdentifierName [] (input xs)}
    {e : Parse c' .IdentifierName [] (input ys)} (a : Decodes c (root d) ps)
    (b : Decodes c' (root e) qs) : codePoints (root d) = codePoints (root e) ↔ ps = qs := by
  rw [a.raw,b.raw,Option.some.injEq]

end Ecma262.Grammar.IdentifierNames
