import Ecma262.RegExp.Static

namespace Checks.RegExpStatic
open Ecma262 Ecma262.Grammar Ecma262.RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def pair := input [40,41]

/-- Parse the empty capturing group using the pinned Pattern grammar. -/
def parsed : Parse (PatternGrammar.config false false true 1) .Pattern [.off .UnicodeMode,.off .UnicodeSetsMode,.on .NamedCaptureGroups] pair := by
  iterate 2 refine Derivation.call (part := pair) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := pair) (ts := [])
    (r := ⟨[],[.call .Alternative [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups],
      .call .Term [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := pair) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl ?_
  refine Derivation.call (part := pair) (ts := [])
    (r := ⟨[],[.call .Atom [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := pair) (ts := [])
    (r := ⟨[],[.chars [40],.opt (.call .GroupSpecifier [.pass .UnicodeMode]),
      .call .Disjunction [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups],
      .chars [41]],.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  refine .chars (ps := [40]) (ts := input [41]) rfl (.skip ?_)
  refine Derivation.call (part := []) (ts := input [41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [41]) (ts := []) rfl .done)
  refine Derivation.call (part := []) (ts := input [41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl .done

theorem parsed_capture :
    validPattern false (root parsed) = true ∧
    countLeftCapturingParensWithin (root parsed) = 1 ∧
    countLeftCapturingParensBefore (root parsed) [0,0,1,0] = some 0 ∧
    countLeftCapturingParensBefore (root parsed) [0,0,1,0,1] = some 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

def chars (ps : List CodePoint) : Node := .terminal (input ps)

def prod (nt : NT) (cs : List Node) : Node :=
  .production nt (cs.flatMap Node.span) (fun _ => false) cs

def token (nt : NT) (ps : List CodePoint) := prod nt [chars ps]

def escPair := prod .RegExpUnicodeEscapeSequence [chars [117],
  token .HexLeadSurrogate [68,56,51,68], chars [92,117],
  token .HexTrailSurrogate [68,69,48,48]]

theorem escaped_pair : characterValue escPair = some 128512 := by decide

theorem unpaired :
    characterValue (prod .RegExpUnicodeEscapeSequence
      [chars [117],token .HexLeadSurrogate [68,56,51,68]]) = some 55357 := by decide

theorem legacy_escapes :
    characterValue (prod .CharacterEscape [token .LegacyOctalEscapeSequence [51,55,55]]) =
      some 255 ∧
    characterValue (prod .ClassEscape [chars [99],token .ClassControlLetter [95]]) = some 31 ∧
    characterValue (prod .ClassAtomNoDash [chars [92]]) = some 92 := by decide

theorem context_sensitive_backspace :
    characterValue (token .ClassEscape [98]) = some 8 ∧
    characterValue (token .ClassSetCharacter [92,98]) = some 8 ∧
    characterValue (prod .ClassAtomNoDash [token .SourceCharacter [98]]) = some 98 := by decide

def literalChar (c : CodePoint) := prod .ClassAtomNoDash [token .SourceCharacter [c]]
def wordClass := prod .ClassAtom [prod .ClassAtomNoDash
  [chars [92],prod .ClassEscape [token .CharacterClassEscape [119]]]]

theorem class_range_modes :
    validClassRange true false (literalChar 97) wordClass = true ∧
    validClassRange true true (literalChar 97) wordClass = false ∧
    validClassRange false false wordClass (literalChar 97) = false ∧
    validClassRange true false (literalChar 122) (literalChar 97) = false := by decide

def letter := prod .RegExpIdentifierStart [token .IdentifierStartChar [120]]
def escLetter := prod .RegExpIdentifierStart [chars [92],
  prod .RegExpUnicodeEscapeSequence [chars [117],token .HexNonSurrogate [48,48,55,56]]]

def name (start : Node) :=
  prod .GroupName [chars [60],prod .RegExpIdentifierName [start],chars [62]]

def group (start : Node) :=
  prod .Term [prod .Atom [chars [40],prod .GroupSpecifier [chars [63],name start],
    prod .Disjunction [prod .Alternative []],chars [41]]]

def alt (term : Node) := prod .Alternative [prod .Alternative [],term]
def separate := prod .Pattern [prod .Disjunction [alt (group letter),chars [124],
  prod .Disjunction [alt (group escLetter)]]]
def together := prod .Pattern [prod .Disjunction [prod .Alternative
  [alt (group letter),group escLetter]]]

theorem escaped_name : capturingGroupName (name letter) = capturingGroupName (name escLetter) :=
  by decide

theorem name_reference_indices :
    ((groupSpecifiersThatMatch separate (name letter)).map fun locs =>
      locs.map (fun g => countLeftCapturingParensBefore separate g.path)) =
        some [some 1,some 2] := by decide

theorem duplicates_depend_on_disjunction :
    validPattern false separate = true ∧ validPattern false together = false := by decide

theorem decimal_reference :
    capturingGroupNumber (token .DecimalEscape [49,48,52]) = 104 := by decide

theorem modifiers :
    validModifiers [] none = true ∧ validModifiers [] (some []) = false ∧
    validModifiers [105,115] (some [109]) = true ∧
    validModifiers [105] (some [105]) = false ∧
    validModifiers [115,115] none = false := by decide

def charOperand := prod .ClassSetOperand [prod .ClassSetCharacter [token .SourceCharacter [120]]]
def stringOperand := prod .ClassSetOperand [prod .ClassStringDisjunction [chars [92,113,123],
  prod .ClassStringDisjunctionContents [prod .ClassString []],chars [125]]]

theorem string_sets :
    mayContainStrings (prod .ClassUnion [charOperand,prod .ClassUnion [stringOperand]]) = true ∧
    mayContainStrings (prod .ClassIntersection [stringOperand,chars [38,38],charOperand]) = false ∧
    mayContainStrings (prod .ClassSubtraction [stringOperand,chars [45,45],charOperand]) = true ∧
    mayContainStrings (prod .ClassSubtraction [charOperand,chars [45,45],stringOperand]) = false :=
  by decide

theorem participation_symmetric (p : Node) (x y : List Nat) :
    mightBothParticipate p x y = mightBothParticipate p y x := by
  unfold mightBothParticipate
  congr 2
  funext split
  exact congrArg (fun b => (split.node.children.length == 3) && b) (Bool.or_comm _ _)

theorem name_backreference :
    let ref := prod .AtomEscape [chars [107],name escLetter]
    validPatternNode false false separate 2 ref = true ∧
    validPatternNode false false (root parsed) 1 ref = false := by decide

def emoji := prod .UnicodePropertyValueExpression
  [token .LoneUnicodePropertyNameOrValue [82,71,73,95,69,109,111,106,105]]

theorem emoji_property :
    mayContainStrings emoji = true ∧ validPropertyExpression true emoji = true ∧
    validPropertyExpression false emoji = false ∧
    validPatternNode false true separate 2
      (prod .CharacterClassEscape [chars [80,123],emoji,chars [125]]) = false := by decide

theorem inverted_strings :
    let contents := prod .ClassContents [prod .ClassSetExpression
      [prod .ClassUnion [stringOperand]]]
    validPatternNode false true separate 2
      (prod .NestedClass [chars [91,94],contents,chars [93]]) = false := by decide

theorem descending_quantifier :
    validPatternNode false false separate 2 (prod .QuantifierPrefix
      [chars [123],token .DecimalDigits [49,48],chars [44],token .DecimalDigits [57],
        chars [125]]) = false := by decide

open PatternGrammar

theorem parsed_ordered : ordered parsed := by
  simp only [parsed,ordered,firstMatch]
  repeat' first | constructor | intro h; contradiction | exact True.intro

theorem parse_group : ParsePattern false [40,41] false false (some (root parsed)) := by
  exact ⟨1,parsed,ordered_recursively _ parsed_ordered,rfl,rfl,rfl⟩

theorem rejects_both_flags (b : Bool) (source : Source) :
    parsePatternResult b source true true (.error [.syntaxError]) := by
  simp [parsePatternResult,ParsePattern,success]

theorem no_empty_errors (b : Bool) (source : Source) (u v : Bool) :
    ¬parsePatternResult b source u v (.error []) := by simp [parsePatternResult]

theorem acceptance_excludes_rejection (b : Bool) (source : Source) (u v : Bool) (tree : Node)
    (parsedOK : ParsePattern b source u v (some tree)) : ¬ParsePattern b source u v none :=
  fun rejected => rejected ⟨tree,parsedOK⟩

theorem bmp_reparse (s : Source) (first tree : Node)
    (ok : accepted true false false false s first)
    (names : first.contains .GroupName)
    (again : accepted true false false true s tree) :
    ParsePattern true s false false (some tree) := by
  refine ⟨first,ok,?_⟩
  rw [ite_eq_left names]
  exact again

theorem bmp_once (s : Source) (tree : Node) (ok : accepted true false false false s tree)
    (noNames : tree.contains .GroupName = false) :
    ParsePattern true s false false (some tree) := by
  refine ⟨tree,ok,?_⟩
  simp [noNames]

theorem earlier_blocks (c : Config) (g : NT → List Rule) (env : Env) (nt : NT)
    (ts : Stream) (head rule : Rule) (others : List Rule)
    (priority : orderedChoice c nt) (rules : g nt = head :: others)
    (matched : matchesRule c g env ts head) (first : firstMatch c g env nt ts rule) :
    rule = head := by
  obtain ⟨before,after,eq,noneEarlier⟩ := first priority
  rw [rules] at eq
  cases before with
  | nil => exact (List.cons.inj eq).1.symm
  | cons x xs =>
    have same : head = x := (List.cons.inj eq).1
    subst x
    exact (noneEarlier head (.head _) matched).elim

/-- Even in the legacy grammar, the class escape b cannot be parsed
as an identity escape, since the backspace rule matches first. -/
theorem class_backspace_first (env : Env) (suffix : Stream) (rule : Rule)
    (first : firstMatch {annexB := true} (productions {annexB := true}) env .ClassEscape
      (input [98] ++ suffix) rule) :
    rule = ⟨[],[.chars [98]],.always⟩ := by
  apply earlier_blocks _ _ _ _ _ _ _ rulesClassEscape_B.tail rfl rfl _ first
  exact ⟨by simp,input [98],suffix,rfl,rfl,⟨.chars (ps := [98]) (ts := suffix) rfl .done⟩⟩

end Checks.RegExpStatic
