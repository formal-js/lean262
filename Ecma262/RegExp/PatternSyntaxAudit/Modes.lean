module

public import Ecma262.Grammar.PatternParameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.PatternSyntaxAudit
open Grammar Grammar.PatternParameters PatternGrammar

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The permitted modes of a node relative to those of its enclosing
Pattern. A class under v has ClassSetExpression instead of either
nonempty legacy range production. A group-name Unicode escape may be
enabled even in a BMP pattern, so its mode is tracked separately. -/
def permitted (web u v : Bool) (nt : NT) (localU localV : Bool) : Bool :=
  match nt with
  | .Pattern | .Disjunction | .Alternative | .Term | .Assertion
  | .CharacterClass | .ClassContents => localU == u && localV == v
  | .Atom => !(web && !u) && localU == u && localV == v
  | .NonemptyClassRanges | .NonemptyClassRangesNoDash | .ClassAtom
  | .ClassAtomNoDash | .ClassEscape => !v && localU == u
  | .AtomEscape | .CharacterEscape | .IdentityEscape | .CharacterClassEscape
  | .GroupSpecifier | .GroupName | .RegExpIdentifierName
  | .RegExpIdentifierStart | .RegExpIdentifierPart => localU == u
  | .RegExpUnicodeEscapeSequence => !u || localU
  | .UnicodeLeadSurrogate | .UnicodeTrailSurrogate => !u
  | .UnicodePropertyValueExpression | .UnicodePropertyName | .UnicodePropertyNameCharacters
  | .UnicodePropertyValue | .LoneUnicodePropertyNameOrValue | .UnicodePropertyValueCharacters
  | .UnicodePropertyValueCharacter | .UnicodePropertyNameCharacter => u
  | .ClassSetExpression | .ClassUnion | .ClassIntersection | .ClassSubtraction
  | .ClassSetRange | .ClassSetOperand | .NestedClass | .ClassStringDisjunction
  | .ClassStringDisjunctionContents | .ClassString | .NonEmptyClassString
  | .ClassSetCharacter | .ClassSetReservedPunctuator => v
  | .QuantifiableAssertion | .ExtendedAtom | .InvalidBracedQuantifier
  | .ExtendedPatternCharacter | .SourceCharacterIdentityEscape | .ClassControlLetter
  | .LegacyOctalEscapeSequence | .NonZeroOctalDigit | .ZeroToThree | .FourToSeven
  | .OctalDigit => web && !u
  | .Quantifier | .QuantifierPrefix | .RegularExpressionModifiers | .RegularExpressionModifier
  | .SyntaxCharacter | .PatternCharacter | .ControlEscape
  | .HexLeadSurrogate | .HexTrailSurrogate | .HexNonSurrogate | .DecimalEscape
  | .AsciiLetter | .CodePoint | .DecimalDigit | .DecimalDigits | .Hex4Digits | .HexDigit
  | .HexDigits | .HexEscapeSequence | .IdentifierPartChar | .IdentifierStartChar
  | .NonZeroDigit | .SourceCharacter | .UnicodeIDContinue | .UnicodeIDStart => true
  | _ => false

namespace ModeCheck

/-- Sep is disabled at all pattern digits. The projected environment
contains precisely the three bits consulted by this certificate. -/
def bound (args : List Argument) (p : Param) (v : Bool) :=
  bindArgs {} (fun _ => v) args p

theorem binding (args : List Argument) (c : Config) (env : Env) (p : Param) :
    bindArgs c env args p = bound args p (env p) := by
  unfold bound bindArgs
  split <;> rfl

def site (web u v a b : Bool) : Atom → Bool
  | .call nt args => permitted web u v nt (bound args .UnicodeMode a)
      (bound args .UnicodeSetsMode b) && !bound args .Sep false
  | .opt child => site web u v a b child
  | .token .. => false
  | _ => true

def skip (a b : Bool) (r : Rule) :=
  r.conditions.contains (.UnicodeMode,!a) || r.conditions.contains (.UnicodeSetsMode,!b) ||
    r.conditions.contains (.Sep,true)

def check (web u v : Bool) (nt : NT) :=
  [false,true].all fun a => [false,true].all fun b =>
    !permitted web u v nt a b || (productions (config web u false 0) nt).all
      (fun row => skip a b row || row.rhs.all (site web u v a b))

theorem certificate (web u v : Bool) (ok : v → u) : symbols.all (check web u v) := by
  cases web <;> cases u <;> cases v <;> first | exact Bool.noConfusion (ok rfl) | rfl

variable {web u v named : Bool} {count : Nat} {env : Env} {nt : NT} {r : Rule}

private theorem enabled (off : env .Sep = false)
    (yes : ∀ p b, (p,b) ∈ r.conditions → env p = b) :
    skip (env .UnicodeMode) (env .UnicodeSetsMode) r = false := by
  simp only [skip,Bool.or_eq_false_iff]
  simp only [Bool.eq_false_iff]
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩
  · exact (show ∀ b : Bool, b ≠ !b by decide) _ (yes _ _ (List.contains_iff_mem.mp h))
  · exact (show ∀ b : Bool, b ≠ !b by decide) _ (yes _ _ (List.contains_iff_mem.mp h))
  · exact Bool.noConfusion (off.symm.trans (yes _ _ (List.contains_iff_mem.mp h)))

private theorem closed (ok : v → u) (off : env .Sep = false)
    (allow : permitted web u v nt (env .UnicodeMode) (env .UnicodeSetsMode))
    (rule : r ∈ productions (config web u named count) nt)
    (yes : ∀ p b, (p,b) ∈ r.conditions → env p = b) :
    r.rhs.all (site web u v (env .UnicodeMode) (env .UnicodeSetsMode)) := by
  have eq : productions (config web u named count) = productions (config web u false 0) := by
    funext j; cases j <;> rfl
  rw [eq] at rule
  have bit (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  have base := List.all_eq_true.mp (certificate web u v ok) _ (all_symbols nt)
  have first := List.all_eq_true.mp base _ (bit (env .UnicodeMode))
  have sub := List.all_eq_true.mp first _ (bit (env .UnicodeSetsMode))
  simp only [allow,Bool.not_true,Bool.false_or] at sub
  have good := List.all_eq_true.mp sub _ rule
  rwa [enabled off yes,Bool.false_or] at good

end ModeCheck

/-- Includes the root itself. Every step references an actual child. -/
inductive Below : Node → Node → Prop where
  | here : Below x x
  | child (mem : y ∈ x.children) (sub : Below y z) : Below x z

def Every (P : Node → Prop) (x : Node) := ∀ y, Below x y → P y

theorem Every.cons {P : Node → Prop} (p : P x) (below : ∀ y ∈ x.children, Every P y) :
    Every P x := by
  intro y sub
  cases sub with
  | here => exact p
  | child mem h => exact below _ mem _ h

theorem Every.child {P : Node → Prop} (all : Every P x) (mem : y ∈ x.children) :
    Every P y := fun _ sub => all _ (.child mem sub)

def Aligned (web u v : Bool) : Node → Prop
  | .terminal _ => True
  | .token .. => False
  | .production nt _ env _ =>
    permitted web u v nt (env .UnicodeMode) (env .UnicodeSetsMode) ∧ env .Sep = false

open ModeCheck
variable {web u v named : Bool} {count : Nat} {env : Env}

private theorem terminal (ts : Grammar.Stream) : Every (Aligned web u v) (.terminal ts) :=
  .cons trivial (by simp [Node.children])

theorem descendants (ok : v → u)
    (d : Derivation (config web u named count) (productions (config web u named count)) env body ts rest)
    (off : env .Sep = false) (safe : body.all (site web u v (env .UnicodeMode) (env .UnicodeSetsMode))) :
    ∀ x ∈ d.forest, Every (Aligned web u v) x := by
  induction d with
  | done => simp [Derivation.forest]
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih off (Bool.and_eq_true_iff.mp safe).2
  | take _ ih => exact ih off safe
  | chars _ _ ih | word _ _ ih | char _ _ ih =>
    rw [Derivation.forest,List.forall_mem_cons]
    exact ⟨terminal _,ih off (Bool.and_eq_true_iff.mp safe).2⟩
  | @call nt r rho args part ts body rest mem yes sub check next left right =>
    obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp safe
    rw [Derivation.forest,List.forall_mem_cons]
    refine ⟨Every.cons ?_ ?_,right off later⟩
    · simp only [Aligned,binding,off]
      exact ⟨(Bool.and_eq_true_iff.mp here).1,(Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp here).2⟩
    · have bits := Bool.and_eq_true_iff.mp here
      have sep : bindArgs (config web u named count) rho args .Sep = false := by
        rw [binding,off]
        exact (Bool.not_eq_true' _).mp bits.2
      exact left sep (ModeCheck.closed ok sep (by rw [binding,binding]; exact bits.1) mem yes)
  | token => contradiction

theorem modes (ok : v → u) (d : Parse (config web u named count)
    .Pattern (arguments u v named) ts) : Every (Aligned web u v) (root d) := by
  have h := descendants ok d rfl (by cases u <;> cases v <;> cases named <;> rfl)
  cases d with
  | call _ _ _ _ tail => cases tail; exact h _ (by simp [root,Derivation.forest])

end Ecma262.RegExp.PatternSyntaxAudit
