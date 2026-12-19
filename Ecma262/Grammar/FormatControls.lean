module

public import Ecma262.Grammar.FormatControls.Lexer
public import Ecma262.Grammar.FormatControls.Pattern

@[expose] public section

namespace Ecma262.Grammar.FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : CodePoint} {c : Config}

/-- For the two join controls, produce a complete identifier derivation,
including its initial ASCII letter. -/
def joined (c : Config) (h : ID_Continue p.val = true) :
    Parse c .IdentifierName [] (input [97,p]) := by
  refine Derivation.call (part := input [97,p]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [97]) (ts := input [p]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · iterate 3
      refine Derivation.call (part := input [97]) (ts := input [p]) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    exact .char rfl .done
  · iterate 3
      refine Derivation.call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    exact .char h .done

theorem joined_iff (c : Config) (cf : IsFormat p) :
    (∃ d : Parse c .IdentifierName [] (input [97,p]), identifierCodePoints (root d) = some [97,p])
      ↔ p.val = 8204 ∨ p.val = 8205 := by
  constructor
  · rintro ⟨d,_⟩
    exact only_join (c := c) (chunk := [97,p]) (rest := []) cf (.inl rfl) ⟨d⟩ (by simp)
  · rintro (h|h)
    · have eq : p = 8204 := Fin.ext h
      subst p
      exact ⟨joined c rfl,rfl⟩
    · have eq : p = 8205 := Fin.ext h
      subst p
      exact ⟨joined c rfl,rfl⟩

/-- Witnesses for the permitted contents of each literal. Both template
values, the decoded strings, and the body text of a valid Unicode
regular expression preserve the character. A flag is a different
position, subject to additional early errors. -/
structure Admitted (c : Config) (p : CodePoint) : Prop where
  comment : ∀ tail, lexical c .Comment ([47,47,p] ++ tail) tail ∧
    lexical c .Comment ([47,42,p,42,47] ++ tail) tail ∧
    lexical c .HashbangComment ([35,33,p] ++ tail) tail
  singleString : ∃ d : Parse c .StringLiteral [] (input [39,p,39]),
    stringSV (root d) = some (units p)
  doubleString : ∃ d : Parse c .StringLiteral [] (input [34,p,34]),
    stringSV (root d) = some (units p)
  noSubstitution : ∃ d : Parse c .NoSubstitutionTemplate [] (input [96,p,96]),
    Preserved (root d) p
  beginTemplate : ∃ d : Parse c .TemplateHead [] (input [96,p,36,123]), Preserved (root d) p
  middleTemplate : ∃ d : Parse c .TemplateMiddle [] (input [125,p,36,123]), Preserved (root d) p
  endTemplate : ∃ d : Parse c .TemplateTail [] (input [125,p,96]), Preserved (root d) p
  pattern : ∃ d : Parse c .RegularExpressionLiteral [] (input [47,p,47,117]),
    RegExp.literalText (root d) = some ([p],[117]) ∧
    RegExp.isValidRegularExpressionLiteral c.annexB (root d)
  flags : ∀ {flags}, p ∈ flags → RegExp.literalFlagsValid flags = false

theorem admitted (c : Config) (ok : Plain p) : Admitted c p := by
  obtain ⟨plainOk,start,mid,endOk⟩ := template_values c ok
  exact ⟨comments c ok,⟨single c ok .done,single_value c ok⟩,
    ⟨double c ok .done,double_value c ok⟩,⟨plain c ok .done,plainOk⟩,
    ⟨head c ok .done,start⟩,⟨middle c ok .done,mid⟩,⟨last c ok .done,endOk⟩,
    ⟨regexp c ok .done,regexp_values c ok⟩,fun mem => flag_exclusion ok mem⟩

/-- The alternatives and restrictions are quantified over all lexical
goals, including the initial goal, all suffixes, and any Annex B setting. -/
structure WhiteBehavior (c : Config) (p : CodePoint) : Prop where
  contents : Admitted c p
  preservesLine : ∀ pending, containsLT (pending ++ [p]) = containsLT pending
  alternative : ∀ (g : Goal) tail, lexical c g.nt (p :: tail) tail
  longest : ∀ (g : Goal) tail, (g = .initial → (c.annexB && !c.moduleGoal) = false) →
    Longest c g (p :: tail) [p] tail
  skip : ∀ (g : Goal) tail rest, lexical c g.nt (p :: tail) rest → trivia c (p :: tail) rest
  significant : ∀ {g src chunk rest}, Longest c g src chunk rest → ¬trivia c src rest →
    p ∈ chunk → Literal c src rest
  finalScan : ∀ first r t pending, Scan c first pending [(r,t)] [p] []

/-- ECMA-262 White Space. The category test in White uses the UCD
General_Category table, while lexical uses the generated productions. -/
theorem white_space (c : Config) (p : CodePoint) :
    (∀ tail rest, lexical c .WhiteSpace (p :: tail) rest ↔ White p ∧ rest = tail) ∧
    (White p → WhiteBehavior c p) :=
  ⟨white_lexical c p,fun w => ⟨admitted c w.plain,fun pending => pending_line pending w,
    fun g => white_alternative c g w,fun g => white_longest c g w,
    fun g _ _ => white_trivia (g := g) w,
    fun step => white_inside w step,fun first r t pending => scan_final c first r t pending w⟩⟩

/-- ECMA-262 Unicode Format-Control Characters. U+FEFF acts as white
space at every token boundary. The two join controls are the only
format controls admitted in the spelling of a nonliteral token. -/
theorem unicode_format_controls (c : Config) (p : CodePoint) (cf : IsFormat p) :
    Admitted c p ∧ (White p ↔ p.val = 65279) ∧ (p.val = 65279 → WhiteBehavior c p) ∧
    (∀ tail rest, ¬lexical c .IdentifierStartChar (p :: tail) rest ∧
      (lexical c .IdentifierPartChar (p :: tail) rest ↔
        (p.val = 8204 ∨ p.val = 8205) ∧ rest = tail)) ∧
    (∀ {g src chunk rest}, Longest c g src chunk rest → ¬trivia c src rest →
      p ∈ chunk → Literal c src rest ∨ ((p.val = 8204 ∨ p.val = 8205) ∧
        (lexical c .IdentifierName src rest ∨ lexical c .PrivateIdentifier src rest))) :=
  ⟨admitted c cf.plain,format_white cf,fun h => (white_space c p).2 ((format_white cf).mpr h),
    identifier_grammar cf c,fun step => format_inside cf step⟩

end Ecma262.Grammar.FormatControls
