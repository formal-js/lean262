module

public import Ecma262.RegExp.CharSet.Case
public import Ecma262.RegExp.Static.Characters

@[expose] public section

namespace Ecma262.RegExp
open Grammar

variable {m : Mode}

def classSetSyntaxCharacter (c : CodePoint) : Bool :=
  ClassSetSyntaxCharacter.contains [c.val]

def classSetReservedDouble (c d : CodePoint) : Bool :=
  ClassSetReservedDoublePunctuator.contains [c.val,d.val]

def classSetReservedPunctuator (c : CodePoint) : Bool :=
  rulesClassSetReservedPunctuator.any fun rule =>
    match rule.rhs with
    | [.chars [n]] => n == c.val
    | _ => false

def Mode.ofValue (mode : Mode) (n : Nat) : Option mode.Character :=
  if h : n < (if mode == .bmp then 65536 else 1114112) then some ⟨n,h⟩ else none

def classCharacter (mode : Mode) (node : Node) : Option mode.Character := do
  mode.ofValue (← characterValue node)

/-- CharacterRange has singleton endpoint sets on its specified domain.
The witnesses extract their unique characters without an arbitrary choice. -/
def characterRange (s t : CharSet m) : CharSet m :=
  .characters fun c => ∃ a b : m.Character,
    s = .singleton a ∧ t = .singleton b ∧ a.val ≤ c.val ∧ c.val ≤ b.val

def CharSet.exactlyOne (s : CharSet m) : Prop := ∃ c, s = .singleton c

def CharSet.restrict (s : CharSet m) (p : Prop) : CharSet m :=
  ⟨fun xs => p ∧ s.mem xs,fun xs h => s.admissible xs h.2⟩

/-- Annex B. If either endpoint is not a singleton the ordinary range
contributes nothing, and in BMP mode all three operands are included. -/
def characterRangeOrUnion (s t : CharSet m) : CharSet m :=
  let dash : m.Character := ⟨45, by cases m <;> decide⟩
  let combined := s.union (t.union (.singleton dash))
  (characterRange s t).union
    (combined.restrict (m = .bmp ∧ ¬(s.exactlyOne ∧ t.exactlyOne)))

theorem singleton_injective (a b : m.Character)
    (eq : CharSet.singleton a = CharSet.singleton b) : a = b := by
  have ha : (CharSet.singleton a).contains a := (CharSet.contains_singleton a a).mpr rfl
  rw [eq] at ha
  exact (CharSet.contains_singleton b a).mp ha

theorem range_contains (a b c : m.Character) :
    (characterRange (.singleton a) (.singleton b)).contains c ↔
      a.val ≤ c.val ∧ c.val ≤ b.val := by
  constructor
  · rintro ⟨x,y,hx,hy,lo,hi⟩
    rw [singleton_injective a x hx,singleton_injective b y hy]
    exact ⟨lo,hi⟩
  · rintro ⟨lo,hi⟩
    exact ⟨a,b,rfl,rfl,lo,hi⟩

theorem legacy_range_fallback (s t : CharSet .bmp) (h : ¬(s.exactlyOne ∧ t.exactlyOne)) :
    characterRangeOrUnion s t = s.union (t.union (.singleton ⟨45,by decide⟩)) := by
  have impossible : ∀ xs, ¬(characterRange s t).mem xs := by
    rintro (_ | ⟨c,_ | ⟨d,tail⟩⟩) member
    · contradiction
    · obtain ⟨a,b,ha,hb,_⟩ := member
      exact h ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    · contradiction
  apply CharSet.ext
  intro xs
  constructor
  · exact fun e => (e.resolve_left (impossible xs)).2
  · exact fun e => .inr ⟨⟨rfl,h⟩,e⟩

def digitCharacters (m : Mode) : CharSet m :=
  .characters fun c => 48 ≤ c.val ∧ c.val ≤ 57

def spaceCharacters (m : Mode) : CharSet m :=
  .characters fun c => NumericText.white c.val = true

def basicClassEscape (m : Mode) (ignoreCase : Bool) : Nat → Option (CharSet m)
  | 100 => some (digitCharacters m)
  | 68 => some (characterComplement ignoreCase (digitCharacters m))
  | 115 => some (spaceCharacters m)
  | 83 => some (characterComplement ignoreCase (spaceCharacters m))
  | 119 => some (maybeSimpleCaseFolding ignoreCase (wordCharacters m ignoreCase))
  | 87 => some (characterComplement ignoreCase
      (maybeSimpleCaseFolding ignoreCase (wordCharacters m ignoreCase)))
  | _ => none

/-- CompileClassSetString is independent of the flags. At this stage
neither the individual characters nor the sequence have been folded. -/
def compileClassSetString (root : Node) : Option (List CodePoint) :=
  root.fold fun node below => do
    match node.symbol,below with
    | some .ClassString,[] => return []
    | some .ClassString,[s] => s
    | some .NonEmptyClassString,[first] => first
    | some .NonEmptyClassString,[first,rest] => return (← first) ++ (← rest)
    | some .ClassSetCharacter,_ => return [← classCharacter .unicodeSets node]
    | _,_ => none

def classStringSet : (mode : Mode) → List CodePoint → Option (CharSet mode)
  | .unicodeSets,s => some (.string s)
  | _,_ => none

structure ClassResult (mode : Mode) where
  charSet : CharSet mode
  invert : Bool

def finishClass (ignoreCase negated : Bool) (s : CharSet m) : ClassResult m :=
  if negated && m == .unicodeSets then ⟨characterComplement ignoreCase s,false⟩
  else ⟨s,negated⟩

/-- The legacy range exception is limited to non-Unicode Annex B
patterns. Reject reversed ranges before constructing the interval. -/
def compileRange (m : Mode) (annexB : Bool) (lo hi : Node) (s t : CharSet m) :
    Option (CharSet m) := do
  if isCharacterClass lo || isCharacterClass hi then
    guard (annexB && m == .bmp)
    return characterRangeOrUnion s t
  let a ← classCharacter m lo
  let b ← classCharacter m hi
  guard (a.val ≤ b.val)
  return if annexB then characterRangeOrUnion s t else characterRange s t

abbrev PropertyCompiler := (m : Mode) → Bool → Bool → List Nat → Option (CharSet m)

/-- Input is the grammar tree of an early-error-free production.
Each immediate child is compiled before its parent. A non-class
subtree (for example the terminal containing a punctuator) has no set.
No expression inside a class string is folded until ClassSetOperand. -/
def compileToCharSetWith (property : PropertyCompiler) (m : Mode) (ignoreCase : Bool)
    (root : Node) (annexB : Bool := false) : Option (CharSet m) :=
  root.fold fun node below => do
    match node.symbol,node.children,below with
    | some .ClassContents,[],[] => return .empty m
    | some .ClassContents,_,[a] | some .ClassSetExpression,_,[a]
    | some .NonemptyClassRanges,_,[a] | some .NonemptyClassRangesNoDash,_,[a]
    | some .ClassUnion,_,[a] => a
    | some .NonemptyClassRanges,_,[a,b] | some .NonemptyClassRangesNoDash,_,[a,b]
    | some .ClassUnion,_,[a,b] => return (← a).union (← b)
    | some .NonemptyClassRanges,[lo,_,hi,_],[a,_,b,tail]
    | some .NonemptyClassRangesNoDash,[lo,_,hi,_],[a,_,b,tail] =>
      let interval ← compileRange m annexB lo hi (← a) (← b)
      return interval.union (← tail)
    | some .ClassAtom,_,_ | some .ClassAtomNoDash,_,_ | some .ClassEscape,_,_ =>
      if isCharacterClass node then return ← below.findSome? id
      return .singleton (← classCharacter m node)
    | some .CharacterClassEscape,[_,body,_],_ =>
      property m ignoreCase (node.text.head? == some 80) body.text
    | some .CharacterClassEscape,_,_ => basicClassEscape m ignoreCase (← node.text.head?)
    | some .UnicodePropertyValueExpression,_,_ => property m ignoreCase false node.text
    | some .ClassIntersection,_,[a,_,b] => return (← a).inter (← b)
    | some .ClassSubtraction,_,[a,_,b] => return (← a).subtract (← b)
    | some .ClassSetRange,[lo,_,hi],[a,_,b] =>
      return maybeSimpleCaseFolding ignoreCase (← compileRange m false lo hi (← a) (← b))
    | some .ClassSetOperand,[operand],[a] =>
      if operand.symbol == some .NestedClass then return ← a
      return maybeSimpleCaseFolding ignoreCase (← a)
    | some .NestedClass,[opening,_,_],[_,a,_] =>
      if opening.text = [91,94] then return characterComplement ignoreCase (← a)
      return ← a
    | some .NestedClass,_,[_,a] => a
    | some .ClassStringDisjunction,_,[_,a,_] => a
    | some .ClassStringDisjunctionContents,[s],_ =>
      classStringSet m (← compileClassSetString s)
    | some .ClassStringDisjunctionContents,[s,_,_],[_,_,rest] =>
      return (← classStringSet m (← compileClassSetString s)).union (← rest)
    | some .ClassSetCharacter,_,_ => return .singleton (← classCharacter m node)
    | _,_,_ => none

def compileCharacterClassWith (property : PropertyCompiler) (mode : Mode) (ignoreCase : Bool)
    (node : Node) (annexB : Bool := false) : Option (ClassResult mode) := do
  let .production .CharacterClass _ _ [opening,contents,_] := node | none
  let s ← compileToCharSetWith property mode ignoreCase contents annexB
  return finishClass ignoreCase (opening.text = [91,94]) s

end Ecma262.RegExp
