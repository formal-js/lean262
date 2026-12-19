module

public import Ecma262.RegExp.Executable.Sets
public import Ecma262.RegExp.Executable.Property

@[expose] public section

namespace Ecma262.RegExp.Executable
open Grammar
namespace ClassBuilder

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {m : Mode}

/-- A total lift of an optional semantic result. A failed compiler
result must be reproduced, and a successful one must receive a view. -/
structure Lift (result : Option (CharSet m)) where
  output : Option (Σ s : CharSet m, {_v : View s // result = some s})
  complete : result.isSome → output.isSome

def absent : Lift (m := m) none := ⟨none,by intro h; contradiction⟩

inductive Stack : List (Option (CharSet m)) → Type
  | nil : Stack []
  | cons (x : Lift s) (xs : Stack ss) : Stack (s :: ss)

/-- The algebra inside compileToCharSetWith. Its equality to the original
fold is checked by definitional reduction before lifting. -/
def action (m : Mode) (ignoreCase annexB : Bool) (node : Node)
    (tag : Option NT) (children : List Node) (below : List (Option (CharSet m))) :
    Option (CharSet m) := do
    match tag,children,below with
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
      propertyEscape m ignoreCase (node.text.head? == some 80) body.text
    | some .CharacterClassEscape,_,_ => basicClassEscape m ignoreCase (← node.text.head?)
    | some .UnicodePropertyValueExpression,_,_ => propertyEscape m ignoreCase false node.text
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

def algebra (m : Mode) (ic annexB : Bool) (node : Node) :=
  action m ic annexB node node.symbol node.children

theorem fold_eq (m : Mode) (ic : Bool) (node : Node) (annexB : Bool) :
    compileToCharSet m ic node annexB = node.fold (algebra m ic annexB) := by rfl

def Stack.first : Stack xs → Lift (xs.findSome? id)
  | .nil => absent
  | .cons (s := none) (ss := ss) _ more => first (xs := ss) more
  | .cons (s := some _) x _ => x

def Stack.hd : Stack (s :: ss) → Lift s
  | .cons x _ => x

def Stack.tl : Stack (s :: ss) → Stack ss
  | .cons _ xs => xs

def done {s : CharSet m} (v : View s) : Lift (some s) := ⟨some ⟨s,v,rfl⟩,fun _ => rfl⟩

def supply (a : Option (CharSet m)) (k : ∀ s, a = some s → View s) : Lift a :=
  match a with
  | none => absent
  | some s => done (k s rfl)

def bind {f : α → Option (CharSet m)} (a : Option α)
    (k : ∀ x, Lift (f x)) : Lift (a >>= f) :=
  match a with
  | none => absent
  | some x => k x

def useEq {a : Option (CharSet m)} {f : CharSet m → Option (CharSet m)}
    (value : Lift a) (k : ∀ s, a = some s → View s → Lift (f s)) : Lift (a >>= f) := by
  cases value with
  | mk output complete =>
    cases output with
    | none =>
      cases a with
      | none => exact absent
      | some => exact False.elim (by have := complete rfl; contradiction)
    | some item =>
      obtain ⟨s,v,eq⟩ := item
      subst a
      exact k s rfl v

def use {a : Option (CharSet m)} {f : CharSet m → Option (CharSet m)}
    (value : Lift a) (k : ∀ s, View s → Lift (f s)) : Lift (a >>= f) :=
  useEq value fun s _ v => k s v

def applyBasic (m : Mode) (ic : Bool) (node : Node) :
    Lift (do basicClassEscape m ic (← node.text.head?)) :=
  bind node.text.head? fun n => supply _ (basic m ic n)

def applyProperty (m : Mode) (ic negative : Bool) (text : List Nat) :
    Lift (propertyEscape m ic negative text) :=
  supply _ (property m ic negative text)

def applyOperand (ic : Bool) (operand : Node) {a : Option (CharSet m)} (x : Lift a) :
    Lift (do
      if operand.symbol == some .NestedClass then return ← a
      return maybeSimpleCaseFolding ic (← a)) := by
  split
  · exact x
  · exact use x fun _ v => done (folding ic v)

def applyNested (ic : Bool) (opening : Node) {a : Option (CharSet m)} (x : Lift a) :
    Lift (do
      if opening.text = [91,94] then return characterComplement ic (← a)
      return ← a) := by
  split
  · exact use x fun _ v => done (complement ic v)
  · exact x

def char (m : Mode) (node : Node) :
    Lift (do return CharSet.singleton (m := m) (← classCharacter m node)) :=
  bind (classCharacter m node) fun c => done (singleton (m := m) c)

def atom (m : Mode) (node : Node) {below : List (Option (CharSet m))} (xs : Stack below) :
    Lift (do
      if isCharacterClass node then return ← below.findSome? id
      return .singleton (← classCharacter m node)) := by
  split
  · exact xs.first
  · exact char m node

def classString (m : Mode) (text : List CodePoint) : Lift (classStringSet m text) :=
  match m with
  | .unicodeSets => done (string text)
  | .bmp | .unicode => absent

variable {ic annexB : Bool} {s t : CharSet m} {lo hi : Node}

/-- Only these syntax-directed cases can yield a character value. -/
def pointSymbols : List NT := [
  .ClassAtom,.ClassAtomNoDash,.ClassEscape,.ClassSetCharacter,
  .CharacterEscape,.ControlEscape,.HexEscapeSequence,.RegExpUnicodeEscapeSequence,
  .HexLeadSurrogate,.HexTrailSurrogate,.HexNonSurrogate,.Hex4Digits,.LegacyOctalEscapeSequence,
  .SourceCharacter,.IdentityEscape,.ClassSetReservedPunctuator]

theorem point_symbols (value : characterValue (.production nt span params cs) = some n) :
    nt ∈ pointSymbols := by
  unfold characterValue at value
  rw [Node.fold] at value
  split at value <;> first | contradiction | (rename_i eq; cases eq; decide)

theorem endpoint_eq {node : Node} {a : m.Character} (plain : isCharacterClass node = false)
    (point : classCharacter m node = some a)
    (built : compileToCharSet m ic node annexB = some s) : s = CharSet.singleton a := by
  have computed : ∃ n, characterValue node = some n := by
    cases h : characterValue node with
    | none => simp [classCharacter,h] at point
    | some n => exact ⟨_,rfl⟩
  obtain ⟨n,value⟩ := computed
  cases node with
  | terminal => contradiction
  | token => contradiction
  | production nt span params cs =>
    have sym := point_symbols value
    rw [fold_eq,Node.fold] at built
    simp only [pointSymbols,List.mem_cons,List.not_mem_nil,or_false] at sym
    rcases sym with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [algebra,action,Node.symbol,plain,point] at built
    all_goals exact built.symm

/-- In an ordinary range whose endpoints have character values, the
two compiled sets are singletons. This also covers v mode, where the
universe of strings prevents exhaustive endpoint classification. -/
def rangeView {used : Bool} (x : View s) (y : View t)
    (left : compileToCharSet m ic lo annexB = some s)
    (right : compileToCharSet m ic hi annexB = some t)
    (r : CharSet m) (ok : compileRange m used lo hi s t = some r) : View r := by
  by_cases escaped : (isCharacterClass lo || isCharacterClass hi) = true
  · have ordinary : m ≠ .unicodeSets := by
      intro isV
      subst m
      simp [compileRange,escaped,guard] at ok
      cases ok
    exact (range used lo hi x y).get (range_total used lo hi x y ordinary) r ok
  · have plain : isCharacterClass lo = false ∧ isCharacterClass hi = false := by
      simpa using escaped
    cases a : classCharacter m lo with
    | none => simp [compileRange,plain,a] at ok
    | some first =>
      cases b : classCharacter m hi with
      | none => simp [compileRange,plain,b] at ok
      | some last =>
        have l := endpoint_eq plain.1 a left
        have h := endpoint_eq plain.2 b right
        subst s t
        let v := singleton (m := m) first
        let w := singleton (m := m) last
        exact (range used lo hi v w).get (range_known used lo hi v w rfl rfl) r ok

def interval (used : Bool) (lo hi : Node)
    {s t : CharSet m} (x : View s) (y : View t)
    (left : compileToCharSet m ic lo annexB = some s)
    (right : compileToCharSet m ic hi annexB = some t) :
    Lift (compileRange m used lo hi s t) :=
  supply _ (rangeView x y left right)

def childrenSets (m : Mode) (ic annexB : Bool) (nodes : List Node) :=
  nodes.map fun n => compileToCharSet m ic n annexB

/-- Every branch runs on the computed children at exactly the same
positions as the original fold. A missing decision procedure never
becomes an empty character set or a different available operand. -/
def step (m : Mode) (ic annexB : Bool) (node : Node) (tag : Option NT)
    (children : List Node) (below : List (Option (CharSet m))) (xs : Stack below)
    (aligned : childrenSets m ic annexB children = below) :
    Lift (action m ic annexB node tag children below) := by
  unfold action
  split
  · exact done (empty m)
  · exact xs.hd
  · exact xs.hd
  · exact xs.hd
  · exact xs.hd
  · exact xs.hd
  · exact use xs.hd fun _ a => use xs.tl.hd fun _ b => done (union a b)
  · exact use xs.hd fun _ a => use xs.tl.hd fun _ b => done (union a b)
  · exact use xs.hd fun _ a => use xs.tl.hd fun _ b => done (union a b)
  · rename_i lo _ hi _ _ _ _ _
    simp only [childrenSets,List.map_cons,List.map_nil,List.cons.injEq] at aligned
    exact useEq xs.hd fun _ ha a => useEq xs.tl.tl.hd fun _ hb b =>
      use (interval annexB lo hi a b (aligned.1.trans ha) (aligned.2.2.1.trans hb)) fun _ v =>
      use xs.tl.tl.tl.hd fun _ rest => done (union v rest)
  · rename_i lo _ hi _ _ _ _ _
    simp only [childrenSets,List.map_cons,List.map_nil,List.cons.injEq] at aligned
    exact useEq xs.hd fun _ ha a => useEq xs.tl.tl.hd fun _ hb b =>
      use (interval annexB lo hi a b (aligned.1.trans ha) (aligned.2.2.1.trans hb)) fun _ v =>
      use xs.tl.tl.tl.hd fun _ rest => done (union v rest)
  · exact atom m node xs
  · exact atom m node xs
  · exact atom m node xs
  · exact applyProperty m ic _ _
  · exact applyBasic m ic node
  · exact applyProperty m ic false node.text
  · exact use xs.hd fun _ a => use xs.tl.tl.hd fun _ b => done (inter a b)
  · exact use xs.hd fun _ a => use xs.tl.tl.hd fun _ b => done (subtract a b)
  · rename_i lo _ hi _ _ _
    simp only [childrenSets,List.map_cons,List.map_nil,List.cons.injEq] at aligned
    exact useEq xs.hd fun _ ha a => useEq xs.tl.tl.hd fun _ hb b =>
      use (interval false lo hi a b (aligned.1.trans ha) (aligned.2.2.1.trans hb)) fun _ v => done (folding ic v)
  · exact applyOperand ic _ xs.hd
  · exact applyNested ic _ xs.tl.hd
  · exact xs.tl.hd
  · exact xs.tl.hd
  · rename_i s
    exact bind (compileClassSetString s) fun text => classString m text
  · rename_i s _ _ _ _ _
    exact bind (compileClassSetString s) fun text => use (classString m text) fun _ v =>
      use xs.tl.tl.hd fun _ rest => done (union v rest)
  · exact char m node
  · exact absent


theorem children_eq (m : Mode) (ic annexB : Bool) (nodes : List Node) :
    Node.foldChildren (algebra m ic annexB) nodes = childrenSets m ic annexB nodes := by
  induction nodes with
  | nil => rfl
  | cons head rest ih =>
    rw [Node.foldChildren,ih,← fold_eq]
    rfl

theorem action_eq (m : Mode) (ic annexB : Bool) (node : Node) :
    compileToCharSet m ic node annexB = algebra m ic annexB node
      (childrenSets m ic annexB node.children) := by
  rw [fold_eq]
  cases node with
  | terminal => rfl
  | token | production => rw [Node.fold,children_eq]; rfl

/-- Pack both projections so that each node is evaluated once. The
proof identifies the semantic result with the original syntax fold. -/
structure Packed (m : Mode) (ic annexB : Bool) (node : Node) where
  result : Option (CharSet m)
  lifted : Lift result
  exactResult : compileToCharSet m ic node annexB = result

structure Children (m : Mode) (ic annexB : Bool) (nodes : List Node) where
  results : List (Option (CharSet m))
  lifted : Stack results
  aligned : childrenSets m ic annexB nodes = results

def pack (node : Node) (below : Children m ic annexB node.children) : Packed m ic annexB node :=
  ⟨algebra m ic annexB node below.results,
    step m ic annexB node node.symbol node.children below.results below.lifted below.aligned,
    by rw [action_eq,below.aligned]⟩

mutual
def build (m : Mode) (ic annexB : Bool) (node : Node) : Packed m ic annexB node :=
  match node with
  | .terminal ts => pack (.terminal ts) ⟨[],.nil,rfl⟩
  | .token nt t cs => pack (.token nt t cs) (buildChildren m ic annexB cs)
  | .production nt ts env cs => pack (.production nt ts env cs) (buildChildren m ic annexB cs)
termination_by structural node

def buildChildren (m : Mode) (ic annexB : Bool) (nodes : List Node) : Children m ic annexB nodes :=
  match nodes with
  | [] => ⟨[],.nil,rfl⟩
  | n :: ns =>
    let x := build m ic annexB n
    let xs := buildChildren m ic annexB ns
    ⟨x.result :: xs.results,.cons x.lifted xs.lifted,by
      rw [← x.exactResult,← xs.aligned]; rfl⟩
termination_by structural nodes
end

def run (m : Mode) (ic : Bool) (node : Node) (annexB : Bool) :
    Lift (compileToCharSet m ic node annexB) :=
  let packed := build m ic annexB node
  packed.exactResult.symm ▸ packed.lifted

def finish {s : CharSet m} (ic negated : Bool) (v : View s) :
    View (finishClass ic negated s).charSet := by
  unfold finishClass
  split
  · exact complement ic v
  · exact v

theorem no_inversion (ic negated : Bool) (s : CharSet m) :
    m = .unicodeSets → (finishClass ic negated s).invert = false := by
  rintro rfl
  cases negated <;> rfl

structure ClassLift (result : Option (ClassResult m)) where
  output : Option (Σ r : ClassResult m, {_v : View r.charSet //
    result = some r ∧ (m = .unicodeSets → r.invert = false)})
  complete : result.isSome → output.isSome

def missing : ClassLift (m := m) none := ⟨none,by intro h; contradiction⟩

def finalClass {a : Option (CharSet m)} (ic neg : Bool) (x : Lift a) :
    ClassLift (do return finishClass ic neg (← a)) := by
  cases x with
  | mk output complete =>
    cases output with
    | none =>
      cases a with
      | none => exact missing
      | some => exact False.elim (by have := complete rfl; contradiction)
    | some item =>
      obtain ⟨s,v,eq⟩ := item
      subst a
      exact ⟨some ⟨finishClass ic neg s,finish ic neg v,rfl,no_inversion ic neg s⟩,fun _ => rfl⟩

def runClass (m : Mode) (ic : Bool) (node : Node) (annexB : Bool) :
    ClassLift (compileCharacterClass m ic node annexB) := by
  unfold compileCharacterClass compileCharacterClassWith
  split
  · rename_i opening contents _
    exact finalClass ic (decide (opening.text = [91,94])) (run m ic contents annexB)
  · exact missing

end ClassBuilder

/-- Successful compilation supplies a decision procedure for the exact
set assigned by CompileToCharSet, including strings in UnicodeSets mode. -/
def compileSet (m : Mode) (ic : Bool) (node : Node) (annexB : Bool) :
    Option (Σ s : CharSet m, {_v : View s // compileToCharSet m ic node annexB = some s}) :=
  (ClassBuilder.run m ic node annexB).output

/-- A v-mode complement is already applied to the character set. No
second inversion can be requested by the resulting class matcher. -/
def compileClass (m : Mode) (ic : Bool) (node : Node) (annexB : Bool) :
    Option (Σ r : ClassResult m, {_v : View r.charSet //
      compileCharacterClass m ic node annexB = some r ∧ (m = .unicodeSets → r.invert = false)}) :=
  (ClassBuilder.runClass m ic node annexB).output

theorem compileSet_iff (m : Mode) (ic : Bool) (node : Node) (annexB : Bool) :
    (compileSet m ic node annexB).isSome ↔ (compileToCharSet m ic node annexB).isSome := by
  refine ⟨?_,(ClassBuilder.run m ic node annexB).complete⟩
  intro someSet
  obtain ⟨⟨s,v,eq⟩,_⟩ := Option.isSome_iff_exists.mp someSet
  rw [eq]
  rfl

theorem compileClass_iff (m : Mode) (ic : Bool) (node : Node) (annexB : Bool) :
    (compileClass m ic node annexB).isSome ↔ (compileCharacterClass m ic node annexB).isSome := by
  refine ⟨?_,(ClassBuilder.runClass m ic node annexB).complete⟩
  intro someClass
  obtain ⟨⟨r,v,eq,_⟩,_⟩ := Option.isSome_iff_exists.mp someClass
  rw [eq]
  rfl

end Ecma262.RegExp.Executable
