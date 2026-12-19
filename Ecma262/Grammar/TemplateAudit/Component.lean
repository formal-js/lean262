module

public import Ecma262.Grammar.TemplateAudit.Sequence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TemplateAudit
open Runtime.SourceAgreement.Localization
open Lexical Numerals Quoted
open StringNumeric (point tokens Base)
open Template

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {k : NT} {ds rest : List Nat} {xs : List Node}

inductive Kind where | single | head | middle | tail
  deriving DecidableEq

namespace Kind

def nt : Kind → NT
  | .single => .NoSubstitutionTemplate
  | .head => .TemplateHead
  | .middle => .TemplateMiddle
  | .tail => .TemplateTail

def goal : Kind → NT
  | .single | .head => .Template
  | .middle | .tail => .TemplateSubstitutionTail

def first : Kind → Nat
  | .single | .head => 96
  | .middle | .tail => 125

def last : Kind → List Nat
  | .single | .tail => [96]
  | .head | .middle => [36,123]

theorem grammar (k : Kind) (c : Config) :
    productions c k.nt =
      [⟨[],[.chars [k.first],.opt (.call .TemplateCharacters []),.chars k.last],.always⟩] := by
  cases k <;> rfl

theorem unique (k : Kind) (c : Config) : Fixed c k.nt := by
  cases k
  · exact noSubstitution c
  · exact templateHead c
  · exact templateMiddle c
  · exact templateTail c

end Kind

variable {kind : Kind} {payload : List Nat} {v : Option Units} {node : Node}

/-- Before String length conversion, the raw spelling of a whole
component consists of just the normalized interior code points. -/
structure Component (node : Node) (payload : List Nat) (v : Option Units) : Prop
    extends Decodes node v where
  raw : rawComponent node = some (rawUnits (payload.map point))

private theorem empty (kind : Kind) (ts : List Nat) :
    Component (make kind.nt clear ts [literal [kind.first],literal kind.last]) [] (some []) := by
  cases kind <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

private theorem nonempty (kind : Kind) (ts : List Nat)
    (h : Decodes (make .TemplateCharacters clear payload xs) v) :
    Component (make kind.nt clear ts [literal [kind.first],
      make .TemplateCharacters clear payload xs,literal kind.last]) payload v := by
  constructor
  · constructor
    · have same (head closing : List Nat) :
          (do return (← [cookedUnits (literal head),cookedUnits
            (make .TemplateCharacters clear payload xs),cookedUnits (literal closing)].mapM id).flatten) =
          v := by
        have nil (ds : List Nat) : cookedUnits (literal ds) = some [] := rfl
        rw [nil,nil,h.cooked]
        cases v <;> simp
      cases kind <;> exact same _ _
    · have same : (false || (false || ((make .TemplateCharacters clear payload xs).contains
          .NotEscapeSequence || (false || false)))) = v.isNone := by simp [h.invalid]
      cases kind <;> exact same
  · have same := congrArg some (raw_text (k := .TemplateCharacters) (xs := xs) payload)
    cases kind <;> exact same

/-- Inversion of every generated component, including interpolation
boundaries. The closing delimiter remains visible to lookahead in the
last template character. -/
theorem component (h : Hit c kind.nt ds rest xs) :
    ∃ payload children v, ds = kind.first :: (payload ++ kind.last) ∧
      xs = literal [kind.first] :: (children ++ [literal kind.last]) ∧
      Sequence c payload (kind.last ++ rest) children v ∧
      Component (make kind.nt clear ds xs) payload v := by
  obtain ⟨r,m,_,d⟩ := h.row
  rw [Kind.grammar,List.mem_singleton] at m
  subst r
  obtain ⟨_,_,rfl,rfl,b⟩ := d.chars
  rcases b.opt with absent|present
  · obtain ⟨rfl,rfl⟩ := absent.raw.bare
    exact ⟨[],[],_,rfl,rfl,.empty,empty kind _⟩
  · obtain ⟨a,_,sub,_,rfl,rfl,k,t⟩ := present.call
    obtain ⟨rfl,rfl⟩ := t.raw.bare
    obtain ⟨v,chars⟩ := sequence k
    exact ⟨a,_,v,rfl,rfl,chars,nonempty kind _ (chars.decodes _ (.head _))⟩

theorem Component.token (h : Component (make kind.nt clear ds xs) payload v) (t : Token) :
    Component (.token kind.nt t [make kind.nt clear ds xs]) payload v := by
  constructor
  · constructor
    · change (do return (← [cookedUnits (make kind.nt clear ds xs)].mapM id).flatten) = _
      rw [h.cooked]
      cases v <;> simp
    · change (kind.nt == NT.NotEscapeSequence || ((make kind.nt clear ds xs).contains
        .NotEscapeSequence || false)) = _
      have no : (kind.nt == NT.NotEscapeSequence) = false := by cases kind <;> rfl
      simp [h.invalid,no]
  · exact h.raw

/-- The scanner-level Template and TemplateSubstitutionTail alternatives
are chain productions. Neither TV nor TRV includes their delimiters. -/
theorem Component.chain (h : Component (make kind.nt clear ds xs) payload v) :
    Component (make kind.goal clear ds [make kind.nt clear ds xs]) payload v := by
  constructor
  · constructor
    · have eq : (do return (← [cookedUnits (make kind.nt clear ds xs)].mapM id).flatten) = v := by
        rw [h.cooked]
        cases v <;> simp
      cases kind <;> exact eq
    · have eq : (false || ((make kind.nt clear ds xs).contains .NotEscapeSequence || false)) =
          v.isNone := by simp [h.invalid]
      cases kind <;> exact eq
  · cases kind <;> exact h.raw

theorem Component.tv_eq (h : Component node payload v) : tv node = v >>= fromUnits := by
  rw [tv,h.cooked]

theorem Component.raw_eq (h : Component node payload v) :
    ∃ ps, Lines (payload.map point) ps ∧ trv node = fromUnits (ps.flatMap UTF16.encode) := by
  obtain ⟨ps,lines,eq⟩ := normalized (payload.map point)
  exact ⟨ps,lines,by rw [trv,h.raw,eq];rfl⟩

theorem Component.cooked_eq (h : Component node payload v) :
    templateString node false =
      match v with
      | none => some none
      | some units => some <$> fromUnits units := by
  rw [templateString,h.invalid,h.tv_eq]
  cases v <;> rfl

theorem Component.invalid_iff (h : Component node payload v) :
    templateString node false = some none ↔ v = none := by
  rw [h.cooked_eq]
  cases v <;> simp

end Ecma262.Grammar.TemplateAudit
