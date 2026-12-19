module

public import Ecma262.RegExp.Reader
public import Ecma262.RegExp.Escape
public import Ecma262.RegExp.Executable

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar

namespace Respell

local instance : DecidableEq Env := fun a b => decidable_of_iff _ (Chart.same a b).symm

/- The parsed tree must be the original tree, including production
parameters, tokens and lexical children. Comparing the source alone
would not justify using the newly discovered derivation as evidence. -/
mutual
def sameNode (x y : Node) : Decidable (x = y) :=
  match x,y with
  | .terminal xs,.terminal ys => decidable_of_iff (xs = ys) (by simp)
  | .production n ts env xs,.production m us other ys =>
    letI : Decidable (xs = ys) := sameForest xs ys
    decidable_of_iff (n = m ∧ ts = us ∧ env = other ∧ xs = ys) (by simp)
  | .token n t xs,.token m u ys =>
    letI : Decidable (xs = ys) := sameForest xs ys
    decidable_of_iff (n = m ∧ t = u ∧ xs = ys) (by simp)
  | .terminal _,.production .. | .terminal _,.token .. | .production ..,.terminal _
  | .production ..,.token .. | .token ..,.terminal _ | .token ..,.production .. =>
    .isFalse (by intro h; contradiction)
termination_by structural x

def sameForest (xs ys : List Node) : Decidable (xs = ys) :=
  match xs,ys with
  | [],[] => .isTrue rfl
  | x :: xs,y :: ys =>
    letI : Decidable (x = y) := sameNode x y
    letI : Decidable (xs = ys) := sameForest xs ys
    decidable_of_iff (x = y ∧ xs = ys) (by simp)
  | [],_ :: _ | _ :: _,[] => .isFalse (by intro h; contradiction)
termination_by structural xs
end

def checkLiteral (escaped flags : JSString) (fuel : Nat) :
    Option (PLift (Escape.literal escaped flags)) := do
  let body := UTF16.stringToCodePoints escaped
  let suffix := UTF16.stringToCodePoints flags
  let d ← (Chart.parse {} .RegularExpressionLiteral []
    (input ([47] ++ body ++ [47] ++ suffix)) fuel).toOption
  if exactSpans : bodyText (root d) = some body ∧ flagText (root d) = some suffix then
    return ⟨d,exactSpans⟩
  else none

def parsed (slots : Slots) (source : JSString) (fuel : Nat) :
    Option {tree : Node // Escape.parses slots source tree} := do
  match ← (parsePattern slots.annexB source slots.flags fuel).toOption with
  | ⟨none,_⟩ => none
  | ⟨some tree,ok⟩ => return ⟨tree,ok⟩

def original (slots : Slots) (fuel : Nat) :
    Option (PLift (Escape.parses slots slots.source slots.pattern)) := do
  let result ← parsed slots slots.source fuel
  match sameNode result.val slots.pattern with
  | .isFalse _ => none
  | .isTrue eq => return ⟨eq ▸ result.property⟩

def identity (slots : Slots) : Option (PLift (Escape.equivalent slots slots.pattern)) := do
  let compiled ← Executable.compiled slots
  match found : captureNames slots.pattern with
  | none => none
  | some names => return ⟨⟨compiled.val,compiled.property,compiled.property⟩,names,found,found⟩

/-- The two derivation shapes that compile to the empty match here.
The non-capturing group is an Atom in the main grammar and an
ExtendedAtom in the Annex B BMP grammar. -/
def emptySyntax : Node → Bool
  | .production .Pattern _ _
      [.production .Disjunction _ _ [.production .Alternative _ _ []]] => true
  | .production .Pattern _ _ [.production .Disjunction _ _
      [.production .Alternative _ _ [.production .Alternative _ _ [],.production .Term _ _
        [.production .Atom _ _ [.terminal _,.production .RegularExpressionModifiers _ _ [],
          .terminal _,.production .Disjunction _ _ [.production .Alternative _ _ []],.terminal _]]]]] =>
    true
  | .production .Pattern _ _ [.production .Disjunction _ _
      [.production .Alternative _ _ [.production .Alternative _ _ [],.production .Term _ _
        [.production .ExtendedAtom _ _ [.terminal _,.production .RegularExpressionModifiers _ _ [],
          .terminal _,.production .Disjunction _ _ [.production .Alternative _ _ []],.terminal _]]]]] =>
    true
  | _ => false

theorem empty_compile (record : Record m) (annex : Bool) (ok : emptySyntax tree = true) :
    compile tree annex record = some (compilePattern record emptyMatcher) := by
  unfold emptySyntax at ok
  split at ok <;> first | contradiction | rfl

theorem empty_captures (ok : emptySyntax tree = true) :
    countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] := by
  unfold emptySyntax at ok
  split at ok <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem sameRecord (slots : Slots) (tree : Node)
    (eq : countLeftCapturingParensWithin slots.pattern = countLeftCapturingParensWithin tree) :
    slots.record = {slots with pattern := tree}.record := by
  simp [Slots.record,eq]

theorem empty_equivalent (slots : Slots) (tree : Node)
    (a : emptySyntax slots.pattern = true) (b : emptySyntax tree = true) :
    Escape.equivalent slots tree := by
  obtain ⟨i,x⟩ := empty_captures a
  obtain ⟨j,y⟩ := empty_captures b
  refine ⟨⟨_,empty_compile slots.record _ a,?_⟩,[],x,y⟩
  rw [← sameRecord slots tree (i.trans j.symm)]
  exact empty_compile _ _ b

def emptyGroup : JSString := ⟨[40,63,58,41],by decide⟩

/- For sources containing a literal delimiter or line terminator, first
suggest a spelling, then reparse it and compare the semantic operands of
the two compilers. A raw character and a CharacterEscape can have the
same operand, even though their derivation trees cannot be equal. -/
local instance : DecidableEq Node := sameNode

/-- The operands observed by CompileToCharSet. Opaque leaves such as
Unicode property escapes must remain syntactically identical. -/
inductive ClassShape where
  | empty
  | opaqueNode (node : Node)
  | point (value : Option Nat)
  | union (left right : ClassShape)
  | inter (left right : ClassShape)
  | subtract (left right : ClassShape)
  | interval (classBound : Bool) (lo hi : Option Nat) (x y rest : ClassShape)
  | setRange (classBound : Bool) (lo hi : Option Nat) (x y : ClassShape)
  | operand (nested : Bool) (x : ClassShape)
  | nested (negated : Bool) (x : ClassShape)
  | strings (xs : Option (List CodePoint))
  deriving DecidableEq

def interval (m : Mode) (annex classBound : Bool) (lo hi : Option Nat)
    (s t : CharSet m) : Option (CharSet m) := do
  if classBound then
    guard (annex && m == .bmp)
    return characterRangeOrUnion s t
  let a ← lo >>= m.ofValue
  let b ← hi >>= m.ofValue
  guard (a.val ≤ b.val)
  return if annex then characterRangeOrUnion s t else characterRange s t

def ClassShape.denote (m : Mode) (ic annex : Bool) : ClassShape → Option (CharSet m)
  | .empty => some (.empty m)
  | .opaqueNode n => compileToCharSet m ic n annex
  | .point value => do return .singleton (← value >>= m.ofValue)
  | .union x y => do return (← x.denote m ic annex).union (← y.denote m ic annex)
  | .inter x y => do return (← x.denote m ic annex).inter (← y.denote m ic annex)
  | .subtract x y => do return (← x.denote m ic annex).subtract (← y.denote m ic annex)
  | .interval isCls lo hi x y rest => do
    let s ← Respell.interval m annex isCls lo hi (← x.denote m ic annex) (← y.denote m ic annex)
    return s.union (← rest.denote m ic annex)
  | .setRange isCls lo hi x y => do
    let s ← Respell.interval m false isCls lo hi (← x.denote m ic annex) (← y.denote m ic annex)
    return maybeSimpleCaseFolding ic s
  | .operand inside x => do
    if inside then return ← x.denote m ic annex
    return maybeSimpleCaseFolding ic (← x.denote m ic annex)
  | .nested negated x => do
    if negated then return characterComplement ic (← x.denote m ic annex)
    return ← x.denote m ic annex
  | .strings xs => do classStringSet m (← xs)

abbrev DescribesSet (node : Node) (s : ClassShape) :=
  ∀ m ic annex, compileToCharSet m ic node annex = s.denote m ic annex

def describeSet (node : Node) : {s : ClassShape // DescribesSet node s} :=
  match node with
  | .production .ClassContents _ _ [] => ⟨.empty,fun _ _ _ => rfl⟩
  | .production .ClassContents _ _ [sub]
  | .production .ClassSetExpression _ _ [sub]
  | .production .NonemptyClassRanges _ _ [sub]
  | .production .NonemptyClassRangesNoDash _ _ [sub]
  | .production .ClassUnion _ _ [sub]
  | .production .ClassStringDisjunction _ _ [_,sub,_]
  | .production .NestedClass _ _ [_,sub] =>
    let x := describeSet sub
    ⟨x.val,fun m ic annex => x.property m ic annex⟩
  | .production .NonemptyClassRanges _ _ [a,b]
  | .production .NonemptyClassRangesNoDash _ _ [a,b]
  | .production .ClassUnion _ _ [a,b] =>
    let x := describeSet a
    let y := describeSet b
    ⟨.union x.val y.val,by
      intro m ic annex
      rw [ClassShape.denote,← x.property,← y.property]
      rfl⟩
  | .production .NonemptyClassRanges _ _ [a,_,b,c]
  | .production .NonemptyClassRangesNoDash _ _ [a,_,b,c] =>
    let x := describeSet a
    let y := describeSet b
    let z := describeSet c
    ⟨.interval (isCharacterClass a || isCharacterClass b) (characterValue a)
        (characterValue b) x.val y.val z.val,by
      intro m ic annex
      rw [ClassShape.denote,← x.property,← y.property,← z.property]
      rfl⟩
  | n@(.production .ClassAtom ..)
  | n@(.production .ClassAtomNoDash ..) =>
    if h : isCharacterClass n then ⟨.opaqueNode n,by intro m ic annex; subst n; rfl⟩
    else ⟨.point (characterValue n),by
      intro m ic annex
      subst n
      rw [Executable.ClassBuilder.fold_eq,Node.fold]
      unfold Executable.ClassBuilder.algebra Executable.ClassBuilder.action
      simp only [Node.symbol,Node.children,h,Bool.false_eq_true,↓reduceIte]
      rfl⟩
  | n@(.production .ClassSetCharacter ..) =>
    ⟨.point (characterValue n),by intro m ic annex; subst n; rfl⟩
  | .production .ClassIntersection _ _ [a,_,b] =>
    let x := describeSet a
    let y := describeSet b
    ⟨.inter x.val y.val,by
      intro m ic annex
      rw [ClassShape.denote,← x.property,← y.property]
      rfl⟩
  | .production .ClassSubtraction _ _ [a,_,b] =>
    let x := describeSet a
    let y := describeSet b
    ⟨.subtract x.val y.val,by
      intro m ic annex
      rw [ClassShape.denote,← x.property,← y.property]
      rfl⟩
  | .production .ClassSetRange _ _ [a,_,b] =>
    let x := describeSet a
    let y := describeSet b
    ⟨.setRange (isCharacterClass a || isCharacterClass b) (characterValue a)
        (characterValue b) x.val y.val,by
      intro m ic annex
      rw [ClassShape.denote,← x.property,← y.property]
      rfl⟩
  | .production .ClassSetOperand _ _ [a] =>
    let x := describeSet a
    ⟨.operand (a.symbol == some .NestedClass) x.val,by
      intro m ic annex
      rw [ClassShape.denote]
      simp only [← x.property]
      rfl⟩
  | .production .NestedClass _ _ [op,a,_] =>
    let x := describeSet a
    ⟨.nested (op.text == [91,94]) x.val,by
      intro m ic annex
      rw [ClassShape.denote]
      simp only [← x.property,beq_iff_eq]
      rfl⟩
  | .production .ClassStringDisjunctionContents _ _ [s] =>
    ⟨.strings (compileClassSetString s),fun _ _ _ => rfl⟩
  | .production .ClassStringDisjunctionContents _ _ [s,_,a] =>
    let x := describeSet a
    ⟨.union (.strings (compileClassSetString s)) x.val,by
      intro m ic annex
      rw [ClassShape.denote,← x.property,ClassShape.denote,bind_assoc]
      rfl⟩
  | n => ⟨.opaqueNode n,fun _ _ _ => rfl⟩
termination_by structural node

inductive Shape where
  | empty
  | literal (value : Option Nat)
  | token (spelling : List Nat)
  | bracket (annex negated : Bool) (body : ClassShape)
  | escape (annex : Bool) (esc : Node)
  | backref (n : Nat)
  | named (indices : Option (List Nat))
  | anchor (op : List Nat)
  | look (op : List Nat) (body : Shape)
  | sequence (x y : Shape)
  | either (x y : Shape)
  | quantified (atom : Shape) (base : Option Nat) (q : Option Quantifier) (count : Nat)
  | captured (index : Option Nat) (body : Shape)
  | modified (add remove : List Nat) (body : Shape)
  deriving DecidableEq

noncomputable def Shape.denote {m : Mode} (r : Record m) (dir : Direction) :
    Shape → Option (Matcher m dir)
  | .empty => some emptyMatcher
  | .literal value => do characterMatcher r (← value)
  | .token spelling =>
    match spelling with
    | [46] => some (dotMatcher r)
    | [92] => characterMatcher r 92
    | _ => none
  | .bracket annex negated body => do
    let cc ← (do
      let s ← body.denote m r.ignoreCase annex
      return finishClass r.ignoreCase negated s)
    return classMatcher r cc.charSet cc.invert
  | .escape annex esc => Compilation.resolve annex (.escape esc) r dir
  | .backref n => do
    guard (0 < n ∧ n ≤ r.capturingGroupsCount)
    return backreferenceMatcher r [n]
  | .named indices => do return backreferenceMatcher r (← indices)
  | .anchor op =>
    match op with
    | [94] => some (beginAssertion r)
    | [36] => some (endAssertion r)
    | [92,98] => some (boundaryAssertion r true)
    | [92,66] => some (boundaryAssertion r false)
    | _ => none
  | .look op body => do
    let inner := if op.contains 60 then Direction.backward else .forward
    return lookaround (← body.denote r inner) (op.getLast? == some 61)
  | .sequence x y => do return matchSequence (← x.denote r dir) (← y.denote r dir)
  | .either x y => do return matchTwoAlternatives (← x.denote r dir) (← y.denote r dir)
  | .quantified atom base q count => do
    let start ← base
    return RegExp.quantified (← atom.denote r dir) (← q) start count
  | .captured index body => do return capture (← index) (← body.denote r dir)
  | .modified add remove body => body.denote (updateModifiers r add remove) dir

def raw (spelling : List Nat) : Shape :=
  .literal (match spelling with | [value] => some value | _ => none)

theorem raw_ok {m : Mode} (r : Record m) (dir : Direction) (xs : List Nat) :
    (do
      let [v] := xs | none
      characterMatcher r v) = (raw xs).denote r dir := by
  match xs with
  | [] | [_] | _ :: _ :: _ => rfl

def namedIndices (pattern name : Node) : Option (List Nat) := do
  let groups ← groupSpecifiersThatMatch pattern name
  groups.mapM fun loc => countLeftCapturingParensBefore pattern loc.path

abbrev Describes (pattern : Node) (annex : Bool) (tree : Node) (path : List Nat) (s : Shape) :=
  ∀ {m : Mode} (r : Record m) (dir : Direction),
    tree.fold (Compilation.emit pattern annex) path r dir = s.denote r dir

/-- The path positions count all children, even terminals. This is
needed for captures below subpatterns and for quantified captures. -/
def describe (pattern : Node) (annex : Bool) (tree : Node) (path : List Nat) :
    Option {s : Shape // Describes pattern annex tree path s} :=
  match tree with
  | .production .Pattern _ _ [sub]
  | .production .Disjunction _ _ [sub]
  | .production .Term _ _ [sub] => do
    let child ← describe pattern annex sub (path ++ [0])
    return ⟨child.val,fun r d => child.property r d⟩
  | .production .Disjunction _ _ [left,_,right] => do
    let x ← describe pattern annex left (path ++ [0])
    let y ← describe pattern annex right (path ++ [2])
    return ⟨.either x.val y.val,by
      intro m r d
      rw [Shape.denote,← x.property,← y.property]
      rfl⟩
  | .production .Alternative _ _ [] => some ⟨.empty,fun _ _ => rfl⟩
  | .production .Alternative _ _ [before,term] => do
    let x ← describe pattern annex before (path ++ [0])
    let y ← describe pattern annex term (path ++ [1])
    return ⟨.sequence x.val y.val,by
      intro m r d
      rw [Shape.denote,← x.property,← y.property]
      rfl⟩
  | .production .Term _ _ [atom,q] => do
    let a ← describe pattern annex atom (path ++ [0])
    return ⟨.quantified a.val (countLeftCapturingParensBefore pattern path)
      (compileQuantifier q) (countLeftCapturingParensWithin atom),by
      intro m r d
      rw [Shape.denote,← a.property]
      rfl⟩
  | .production .Assertion _ _ [.production .QuantifiableAssertion ts env ns] => do
    let child ← describe pattern annex (.production .QuantifiableAssertion ts env ns) (path ++ [0])
    return ⟨child.val,fun r d => child.property r d⟩
  | .production .Assertion _ _ [.terminal ts] =>
    some ⟨.anchor (spelling ts),fun _ _ => rfl⟩
  | .production .Assertion _ _ [.terminal ts,sub,_]
  | .production .QuantifiableAssertion _ _ [.terminal ts,sub,_] => do
    let body ← describe pattern annex sub (path ++ [1])
    return ⟨.look (spelling ts) body.val,by
      intro m r d
      rw [Shape.denote]
      simp only [← body.property]
      rfl⟩
  | .production .Atom _ _ [.production .CharacterClass _ _ [op,contents,_]]
  | .production .ExtendedAtom _ _ [.production .CharacterClass _ _ [op,contents,_]] =>
    let body := describeSet contents
    some ⟨.bracket annex (decide (op.text = [91,94])) body.val,by
      intro m r d
      rw [Shape.denote,← body.property]
      rfl⟩
  | .production .Atom _ _ [.terminal _,.production .AtomEscape _ _ [esc@(.production .CharacterClassEscape ..)]]
  | .production .ExtendedAtom _ _ [.terminal _,.production .AtomEscape _ _ [esc@(.production .CharacterClassEscape ..)]] =>
    some ⟨.escape annex esc,by intro m r d; subst esc; rfl⟩
  | .production .Atom _ _ [.terminal _,.production .AtomEscape _ _ [dec@(.production .DecimalEscape ..)]]
  | .production .ExtendedAtom _ _ [.terminal _,.production .AtomEscape _ _ [dec@(.production .DecimalEscape ..)]] =>
    some ⟨.backref (capturingGroupNumber dec),by intro m r d; subst dec; rfl⟩
  | .production .Atom _ _ [.terminal _,.production .AtomEscape _ _ [.terminal _,name@(.production .GroupName ..)]]
  | .production .ExtendedAtom _ _ [.terminal _,.production .AtomEscape _ _ [.terminal _,name@(.production .GroupName ..)]] =>
    some ⟨.named (namedIndices pattern name),by
      intro m r d
      subst name
      rw [Shape.denote,namedIndices,bind_assoc]
      rfl⟩
  | .production .Atom _ _ [ch@(.production .PatternCharacter ..)]
  | .production .ExtendedAtom _ _ [ch@(.production .ExtendedPatternCharacter ..)] =>
    some ⟨raw ch.text,by intro m r d; subst ch; exact raw_ok r d _⟩
  | .production .Atom _ _ [tok@(.terminal _)]
  | .production .ExtendedAtom _ _ [tok@(.terminal _)] =>
    some ⟨.token tok.text,by intro m r d; subst tok; rfl⟩
  | .production .Atom _ _ [.terminal _,.production .AtomEscape _ _ [esc@(.production .CharacterEscape ..)]]
  | .production .ExtendedAtom _ _ [.terminal _,.production .AtomEscape _ _ [esc@(.production .CharacterEscape ..)]] =>
    some ⟨.literal (characterValue esc),by intro m r d; subst esc; rfl⟩
  | .production .Atom _ _ [.terminal _,sub,_]
  | .production .ExtendedAtom _ _ [.terminal _,sub,_] => do
    let body ← describe pattern annex sub (path ++ [1])
    return ⟨.captured (countLeftCapturingParensBefore pattern path) body.val,by
      intro m r d
      rw [Shape.denote,← body.property]
      rfl⟩
  | .production .Atom _ _ [.terminal _,_,sub,_]
  | .production .ExtendedAtom _ _ [.terminal _,_,sub,_] => do
    let body ← describe pattern annex sub (path ++ [2])
    return ⟨.captured (countLeftCapturingParensBefore pattern path) body.val,by
      intro m r d
      rw [Shape.denote,← body.property]
      rfl⟩
  | .production .Atom _ _ [.terminal _,add,_,sub,_]
  | .production .ExtendedAtom _ _ [.terminal _,add,_,sub,_] => do
    let body ← describe pattern annex sub (path ++ [3])
    return ⟨.modified add.text [] body.val,fun r d =>
      body.property (updateModifiers r add.text []) d⟩
  | .production .Atom _ _ [.terminal _,add,_,remove,_,sub,_]
  | .production .ExtendedAtom _ _ [.terminal _,add,_,remove,_,sub,_] => do
    let body ← describe pattern annex sub (path ++ [5])
    return ⟨.modified add.text remove.text body.val,fun r d =>
      body.property (updateModifiers r add.text remove.text) d⟩
  | _ => none
termination_by structural tree

theorem sameCompile {a b : Node} {annex : Bool} {x y : Shape}
    (ha : Describes a annex a [] x) (hb : Describes b annex b [] y) (eq : x = y)
    (r : Record m) : compile a annex r = compile b annex r := by
  unfold compile compileSubpattern
  rw [ha,hb,eq]

def equivalent (slots : Slots) (candidate : Node) :
    Option (PLift (Escape.equivalent slots candidate)) := do
  let left ← describe slots.pattern slots.annexB slots.pattern []
  let right ← describe candidate slots.annexB candidate []
  if ok : left.val = right.val ∧
      countLeftCapturingParensWithin slots.pattern = countLeftCapturingParensWithin candidate then
    let compiled ← Executable.compiled slots
    match found : captureNames slots.pattern with
    | none => none
    | some names =>
      if same : captureNames candidate = some names then
        return ⟨⟨compiled.val,compiled.property,by
          rw [← sameRecord slots candidate ok.2,← sameCompile left.property right.property ok.1]
          exact compiled.property⟩,names,found,same⟩
      else none
  else none

def special (u : Unit16) : Option Units :=
  match u.val with
  | 47 => some [92,47]
  | 10 => some [92,110]
  | 13 => some [92,114]
  | 8232 | 8233 => some (Escape.unicodeEscape u)
  | _ => none

/-- Preserve existing escape pairs, including paired reverse solidus,
and avoid changing slashes inside classes. Both lexical legality and
semantic preservation are checked separately. -/
def propose (inClass : Bool) : Units → Units
  | [] => []
  | [u] => (special u).getD [u]
  | u :: v :: rest =>
    if u.val = 92 then (special v).getD [u,v] ++ propose inClass rest
    else
      let inside := if u.val = 91 then true else if u.val = 93 then false else inClass
      let here := if inClass && u.val == 47 then [u] else (special u).getD [u]
      here ++ propose inside (v :: rest)

end Respell

open Respell

/-- A failed certificate is inconclusive. The caller must additionally
respect the heap's previous choice for the same source and flags. -/
def escapePattern (slots : Slots) (fuel : Nat) :
    Option {s : JSString // EscapePattern slots s} := do
  if flags : validFlags slots.flags then
    let old ← original slots fuel
    if slots.source.val.isEmpty then
      let literal ← checkLiteral emptyGroup slots.flags fuel
      let next ← parsed slots emptyGroup fuel
      if both : emptySyntax slots.pattern = true ∧ emptySyntax next.val = true then
        return ⟨emptyGroup,flags,old.down,literal.down,next.val,next.property,
          empty_equivalent slots next.val both.1 both.2⟩
      else return ← none
    match checkLiteral slots.source slots.flags fuel with
    | some literal =>
      let eq ← identity slots
      return ⟨slots.source,flags,old.down,literal.down,slots.pattern,old.down,eq.down⟩
    | none =>
      let escaped ← fromUnits (propose false slots.source.val)
      let literal ← checkLiteral escaped slots.flags fuel
      let next ← parsed slots escaped fuel
      let proof ← equivalent slots next.val
      return ⟨escaped,flags,old.down,literal.down,next.val,next.property,proof.down⟩
  else none

end Ecma262.RegExp.Reader
