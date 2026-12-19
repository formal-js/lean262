module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.CaseClause

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
open Grammar Chart.LexicalTotal Layouts Nesting Categories Chains

/-- Recognize unescaped case and default keywords at depth zero. A
preceding dot or optional chaining punctuator suppresses the marker.
A numeric token beginning with a dot never counts as that punctuator. -/
def label : Categories.Kind → Option Bool
  | .exact [99,97,115,101] => some false
  | .exact [100,101,102,97,117,108,116] => some true
  | _ => none

def dot : Categories.Kind → Bool
  | .exact [46] | .exact [63,46] => true
  | _ => false

def allowed : NT → Bool
  | .LiteralPropertyName | .ModuleExportName | .AttributeKey | .ExportDeclaration
  | .PropertyName | .ModuleItem | .ImportSpecifier | .WithEntries | .ExportFromClause | .ExportSpecifier
  | .Module | .ModuleBody | .ModuleItemList | .ExportsList | .ImportsList | .AssignmentProperty | .AssignmentPropertyList
  | .PropertyDefinition | .PropertyDefinitionList | .BindingProperty | .BindingPropertyList | .ClassElementName
  | .MethodDefinition | .GeneratorMethod | .AsyncMethod | .AsyncGeneratorMethod | .FieldDefinition | .ClassElement | .ClassElementList | .ClassBody
  | .NativeFunction | .CaseClause | .CaseClauses | .DefaultClause | .TemplateSpans => false
  | _ => true

def safe (prev : Bool) (v : Categories.Kind) := prev || (label v).isNone

def allows (level : Int) (prev : Bool) : List Atom → Bool
  | [] => level == 0 && !prev
  | a :: row =>
    if level = 0 then match a with
      | .word word =>
        let k := Operators.identify word
        safe prev k && allows (physical word).1 (dot k) row
      | .token nt _ =>
        (possibilities nt).all (fun k => safe prev k && !dot k) &&
          allows (lexical nt).1 false row
      | .call nt _ =>
        allowed nt && (!prev || !Rank.nullable nt) && allows 0 false row
      | _ => false
    else decide (0 < level) && allows (level + (symbol a).1) prev row

def checks (c : Config) (nt : NT) :=
  !(allowed nt) || (delta nt == 0 && (nt == .Identifier ||
    ((rows c nt).all (allows 0 false) && (Rank.nullable nt || (rows c nt).all (allows 0 true)))))

def syntaxList := (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).map NT.ofNat

set_option smartUnfolding false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem verified (c : Config) :
    syntaxList.all (checks c) = true := by
  cases c with
  | mk a _ s _ _ _ =>
    cases a
    · rfl
    cases s <;> rfl

def fromDot (nt : NT) (prev : Bool) := !prev || !Rank.nullable nt

theorem checked (syn : LexicalAudit.syntactic nt) (yes : allowed nt = true)
    (start : fromDot nt prev = true) :
    delta nt = 0 ∧ (nt = .Identifier ∨ (rows c nt).all (allows 0 prev) = true) := by
  have bounds := of_decide_eq_true syn
  have m : nt ∈ syntaxList := List.mem_map.mpr
    ⟨nt.ctorIdx,by simp only [List.mem_range'_1];omega,by cases nt <;> rfl⟩
  have ok := List.all_eq_true.mp (verified c) _ m
  simp only [checks,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1,ok.2.imp_right fun h => ?_⟩
  cases prev
  · exact h.1
  · exact (h.2.resolve_left (by intro e;unfold fromDot at start;rw [e] at start;contradiction))

/-- The last case identifies the final item of a CaseClauses list.
The default and the first subsequent case delimit the default clause. -/
structure Marks where
  lastCase : Option Nat := none
  firstCase : Option Nat := none
  lastDefault : Option Nat := none

def marked (m : Marks) (n : Nat) (v : Bool) : Marks :=
  if v then ⟨none,none,some n⟩
  else ⟨some n,m.firstCase.or (some n),m.lastDefault⟩

structure Cursor where
  level : Int := 0
  prev : Bool := false
  pos : Nat := 0
  marks : Marks := {}

def advance (s : Cursor) (t : Token) : Cursor :=
  let k := Operators.identify (spellingOf t)
  let marks := if s.level = 0 ∧ s.prev = false then
    match label k with
    | some v => marked s.marks s.pos v
    | none => s.marks
    else s.marks
  ⟨s.level + (stamp t).1,if s.level = 0 then dot k else s.prev,s.pos + 1,marks⟩

def scan (s : Cursor) (ts : Stream) := ts.foldl advance s

theorem append (s : Cursor) (xs ys : Stream) :
    scan s (xs ++ ys) = scan (scan s xs) ys := List.foldl_append

theorem next (s : Cursor) (t : Token) (ts : Stream) :
    scan s (t :: ts) = scan (advance s t) ts := rfl

theorem length (s : Cursor) (ts : Stream) :
    (scan s ts).pos = s.pos + ts.length := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [next,ih,List.length_cons]
    change s.pos + 1 + ts.length = _
    omega

theorem level (s : Cursor) (ts : Stream) :
    (scan s ts).level = s.level + depth ts := by
  induction ts generalizing s with
  | nil => simp [scan,depth]
  | cons t ts ih =>
    rw [next,ih,cons]
    exact Int.add_assoc _ _ _

def Holds (s v : Cursor) (prev : Bool) := v.prev = prev ∧ v.marks = s.marks

theorem Holds.trans (a : Holds s t p) (b : Holds t u q) : Holds s u q :=
  ⟨b.1,b.2.trans a.2⟩

theorem hidden (above : 0 < s.level) (inside : Enclosure.Nonnegative ts) :
    Holds s (scan s ts) s.prev := by
  have walk (q : Cursor) (ys : Stream)
      (h : ∀ a t b, ys = a ++ t :: b → 0 < q.level + depth a) :
      Holds q (scan q ys) q.prev := by
    induction ys generalizing q with
    | nil => exact ⟨rfl,rfl⟩
    | cons t ys ih =>
      have nonzero : q.level ≠ 0 := by
        have hit := h [] t ys rfl
        change 0 < q.level + 0 at hit
        omega
      have step : Holds q (advance q t) q.prev := by simp [Holds,advance,nonzero]
      have rest := ih (advance q t) (by
        intro a u b e
        have hit := h (t :: a) u b (by rw [e];rfl)
        rw [cons,←Int.add_assoc] at hit
        exact hit)
      rw [step.1] at rest
      exact step.trans rest
  apply walk
  intro a t b e
  have check := inside a t b e
  omega

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Switch
