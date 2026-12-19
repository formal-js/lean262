module

public import Ecma262.Runtime.SourceAgreement.Localization.Cuts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Nesting
open Grammar LexicalAudit

/-- The first component changes the depth by one per opening or closing
delimiter. The second orders potential separator tokens. A word of rank
14 serves only as a delimiter or as ordinary text. -/
def plain : List Nat → Int × Int
  | [40] | [91] | [123] => (1,14)
  | [41] | [93] => (-1,14)
  | [59] => (0,0)
  | [44] => (0,1)
  | [61] => (0,2)
  | [61,62] => (0,3)
  | [63] => (0,4)
  | [63,63] => (0,5)
  | [124,124] => (0,6)
  | [38,38] => (0,7)
  | [124] => (0,8)
  | [94] => (0,9)
  | [38] => (0,10)
  | [61,61] | [61,61,61] | [33,61] | [33,61,61] => (0,11)
  | [60,60] | [62,62] | [62,62,62] => (0,12)
  | [42,42] => (0,13)
  | _ => (0,14)

def leads : List Nat :=
  [40,91,123,41,93,125,96,59,44,61,63,124,38,94,33,60,62,42]

/-- A template chunk ends in a backtick or in the opening delimiter
of another substitution. A single right brace also lowers the depth. -/
def physical (word : List Nat) : Int × Int :=
  match word with
  | [] => (0,14)
  | p :: ps =>
    if !leads.contains p then (0,14) else
    if p = 96 then (if ps.getLast? = some 123 then 1 else 0,14) else
    if p = 125 then (if ps.getLast? = some 123 then 0 else -1,14) else
    plain word

def lexical : NT → Int × Int
  | .TemplateHead => (1,14)
  | .TemplateTail => (-1,14)
  | _ => (0,14)

private def excluded : List NT :=
  [.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,
   .NonDecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonZeroDigit,.NullLiteral,.NumericLiteral,.OctalIntegerLiteral,.PrivateIdentifier,
   .RegularExpressionLiteral,.StringLiteral,.UnicodeIDStart]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000 in
private theorem closed (c : Config) {p : CodePoint} (h : leads.contains p.val = true) :
    ParseFailure.Closed c excluded p := by
  have all : ([40,91,123,41,93,125,96,59,44,61,63,124,38,94,33,60,62,42] : List CodePoint).all
      (ParseFailure.Closed c excluded) = true := by rfl
  apply List.all_eq_true.mp all
  simp only [leads,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  simp only [Fin.ext_iff]
  exact h

private theorem ordinary (h : nt ∈ excluded)
    (d : Derivation c (productions c) env [.call nt args] (input ps) []) :
    physical (ps.map Fin.val) = (0,14) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have no : leads.contains p.val = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      exact ParseFailure.Closed.noStart (closed c bad) d (List.contains_iff_mem.mpr h)
        (t := ⟨[p],false,[]⟩) (tail := input ps) (suffix := []) rfl rfl
    simp only [List.map_cons,physical,no,Bool.not_false,ite_true]

private theorem chunk (d : Derivation c (productions c) env
    [.chars [lead], .opt (.call .TemplateCharacters []), .chars ending] ts []) :
    ∃ mid, spelling ts = lead :: (mid ++ ending) := by
  cases d with
  | chars l d =>
    cases d with
    | skip d =>
      cases d with
      | chars r d =>
        cases d
        refine ⟨[],?_⟩
        have app (a b : Stream) : spelling (a ++ b) = spelling a ++ spelling b :=
          List.flatMap_append
        rw [List.append_nil,app,Notation.spelling_input,Notation.spelling_input,l,r]
        rfl
    | take d =>
      cases d with
      | @call _ _ _ _ part _ _ _ _ _ _ _ d =>
        cases d with
        | chars r d =>
          cases d
          refine ⟨spelling part,?_⟩
          have app (a b : Stream) : spelling (a ++ b) = spelling a ++ spelling b :=
            List.flatMap_append
          rw [List.append_nil,app,app,Notation.spelling_input,Notation.spelling_input,l,r]
          rfl


/-- Every terminal produced via a lexical nonterminal has the predicted
depth change and cannot be a separator. This includes all string and
regexp tokens, irrespective of their interior punctuation. -/
theorem lexical_sound (syn : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) env [.call nt args] (input ps) []) :
    physical (ps.map Fin.val) = lexical nt := by
  simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at syn
  rcases syn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact ordinary (by decide) d
  · obtain ⟨mid,eq⟩ := Ecma262.Grammar.Chart.Prefix.Levels.template (first := 96) (last := [36,123]) rfl d
    rw [eq]
    simp [physical,leads,lexical]
  · obtain ⟨mid,eq⟩ := Ecma262.Grammar.Chart.Prefix.Levels.template (first := 125) (last := [36,123]) rfl d
    rw [eq]
    simp [physical,leads,lexical]
  · obtain ⟨mid,eq⟩ := Ecma262.Grammar.Chart.Prefix.Levels.template (first := 125) (last := [96]) rfl d
    rw [eq]
    simp [physical,leads,lexical]
  · obtain ⟨mid,eq⟩ := Ecma262.Grammar.Chart.Prefix.Levels.template (first := 96) (last := [96]) rfl d
    rw [eq]
    simp [physical,leads,lexical]

end Ecma262.Runtime.SourceAgreement.Localization.Nesting
