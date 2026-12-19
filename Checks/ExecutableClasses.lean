import Ecma262.RegExp.Executable.Classes
import Checks.RegExpCharSet

namespace Checks.ExecutableClasses
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Executable
open Checks.RegExpCharSet

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def classTest (m : Mode) (ic : Bool) (n : Node) (input : List m.Character) :
    Option (Bool × Bool) := do
  let ⟨r,v,_⟩ ← compileClass m ic n false
  return (r.invert,@decide _ (v.member input))

def setTest (m : Mode) (ic : Bool) (n : Node) (annexB : Bool) (input : List m.Character) :
    Option Bool := do
  let ⟨_,v,_⟩ ← compileSet m ic n annexB
  return @decide _ (v.member input)

theorem q_empty :
    classTest .unicodeSets false (root qEmpty) [] = some (false,true) ∧
    classTest .unicodeSets false (root qEmpty) [97] = some (false,false) := by
  exact ⟨rfl,rfl⟩

theorem negated :
    classTest .unicodeSets false (root (invertedEmpty vFlags)) [97] = some (false,true) ∧
    classTest .unicode false (root (invertedEmpty [.on .UnicodeMode])) [97] = some (true,false) := by
  exact ⟨rfl,rfl⟩


def chars (ps : Source) := Node.terminal (input ps)
def prod (nt : NT) (cs : List Node) : Node :=
  .production nt (cs.flatMap Node.span) (fun _ => false) cs

def source (p : CodePoint) := prod .SourceCharacter [chars [p]]
def setChar (p : CodePoint) := prod .ClassSetCharacter [source p]
def setRange (a b : CodePoint) := prod .ClassSetRange [setChar a,chars [45],setChar b]
def operand (p : CodePoint) := prod .ClassSetOperand [setChar p]
def escape (p : CodePoint) := prod .CharacterClassEscape [chars [p]]
def plain (p : CodePoint) := prod .ClassAtom [prod .ClassAtomNoDash [source p]]
def escapedAtom (p : CodePoint) :=
  prod .ClassAtom [prod .ClassAtomNoDash [chars [92],prod .ClassEscape [escape p]]]
def legacy := prod .NonemptyClassRanges
  [escapedAtom 100,chars [45],plain 122,prod .ClassContents []]

def nested :=
  prod .ClassSetOperand [prod .NestedClass [chars [91,94],prod .ClassContents [
    prod .ClassSetExpression [prod .ClassUnion [setRange 97 122]]],chars [93]]]

def intersect := prod .ClassIntersection [nested,chars [38,38],operand 65]
def subtractSet := prod .ClassSubtraction [nested,chars [45,45],operand 65]

def strings := prod .ClassStringDisjunctionContents [root escaped,chars [124],
  prod .ClassStringDisjunctionContents [root emptyString]]

theorem alternatives :
    setTest .unicodeSets false strings false [] = some true ∧
    setTest .unicodeSets false strings false [38,8] = some true ∧
    setTest .unicodeSets false strings false [38] = some false :=
  ⟨rfl,rfl,rfl⟩

theorem reversed : compileSet .unicodeSets false (setRange 122 97) false = none := rfl



theorem unicodeRange :
    setTest .unicodeSets false (setRange 97 122) false [110] = some true := rfl

theorem strictDash : setTest .bmp false legacy false [45] = none := rfl

theorem nestedIntersection :
    setTest .unicodeSets false intersect false [65] = some true := rfl

def ascii (neg : Bool) : Node :=
  prod .CharacterClassEscape [chars [if neg then 80 else 112,123],
    prod .UnicodePropertyValueExpression [chars [65,83,67,73,73]],chars [125]]

theorem asciiYes : setTest .unicode false (ascii false) false [65] = some true := rfl
theorem asciiNo : setTest .unicode false (ascii true) false [65] = some false := rfl


theorem lifting {m : Mode} {n : Node} {ic annexB : Bool} {s : CharSet m} {input : List m.Character}
    (built : (compileSet m ic n annexB).isSome) (eq : compileToCharSet m ic n annexB = some s) :
    setTest m ic n annexB input = some true ↔ s.mem input := by
  unfold setTest
  cases h : compileSet m ic n annexB with
  | none => rw [h] at built; contradiction
  | some result =>
    obtain ⟨set,view,p⟩ := result
    cases Option.some.inj (p.symm.trans eq)
    change some (@decide _ (view.member input)) = some true ↔ _
    rw [Option.some.injEq]
    exact @decide_eq_true_iff _ (view.member input)

theorem legacyDash : setTest .bmp false legacy true [45] = some true := by
  have eq : compileToCharSet .bmp false legacy true = some
      ((characterRangeOrUnion (digitCharacters .bmp) (.singleton 122)).union (.empty .bmp)) := rfl
  apply (lifting rfl eq).mpr
  apply Or.inl
  rw [legacy_range_fallback _ _ (fun h => digit_not_single h.1)]
  exact .inr (.inr rfl)

theorem nestedSubtraction :
    setTest .unicodeSets false subtractSet false [65] = some false ∧
    setTest .unicodeSets false subtractSet false [66] = some true :=
  ⟨rfl,rfl⟩


theorem class_lifting {m : Mode} {n : Node} {ic : Bool} {r : ClassResult m}
    {input : List m.Character}
    (built : (compileClass m ic n false).isSome) (eq : compileCharacterClass m ic n false = some r) :
    classTest m ic n input = some (r.invert,true) ↔ r.charSet.mem input := by
  unfold classTest
  cases h : compileClass m ic n false with
  | none => rw [h] at built; contradiction
  | some result =>
    obtain ⟨set,view,p⟩ := result
    cases Option.some.inj (p.1.symm.trans eq)
    change some (r.invert,@decide _ (view.member input)) = some (r.invert,true) ↔ _
    rw [Option.some.injEq,Prod.mk.injEq,and_iff_right rfl]
    exact @decide_eq_true_iff _ (view.member input)

theorem folded_empty : classTest .unicodeSets true (root qEmpty) [] = some (false,true) := by
  have eq : compileCharacterClass .unicodeSets true (root qEmpty) =
      some ⟨maybeSimpleCaseFolding true (.string []),false⟩ := rfl
  exact (class_lifting rfl eq).mpr ((fold_empty _).mpr rfl)

end Checks.ExecutableClasses
