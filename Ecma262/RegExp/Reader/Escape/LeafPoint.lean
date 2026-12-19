module

public import Ecma262.RegExp.Reader.Escape.LeafModes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def Total (k : Context) (node : Node) :=
  ∀ ic, (compileToCharSet (mode k) ic node k.annex).isSome = true

def Scalar (node : Node) := Decoded node ∧ isCharacterClass node = false

def UnitClass (k : Context) (node : Node) :=
  Total k node ∧ (isCharacterClass node = false → Decoded node)

def unitOnly : NT → Bool
  | .CharacterEscape | .SyntaxCharacter | .IdentityEscape | .SourceCharacter
  | .ClassSetReservedPunctuator | .ClassSetCharacter | .RegExpUnicodeEscapeSequence
  | .HexEscapeSequence | .ControlEscape | .HexLeadSurrogate | .HexTrailSurrogate
  | .HexNonSurrogate | .Hex4Digits | .CodePoint | .HexDigits | .HexDigit
  | .NumericLiteralSeparator | .AsciiLetter => true
  | _ => false

def unitAtom : Atom → Bool
  | .call n _ => unitOnly n
  | .chars _ | .char _ | .look .. => true
  | _ => false

variable {nt : NT} {c : Config} {ρ : Env} {r : Rule} {k : Context}
    {ts rest part : Grammar.Stream} {body : List Atom} {x : Node}

private theorem inherit (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (unit : unitOnly nt = true) :
    nt ≠ .CharacterClassEscape ∧ r.rhs.all unitAtom = true := by
  have known : role nt ≠ .unknown := by
    unfold unitOnly at unit;split at unit <;> first | decide | contradiction
  rw [main_rules main known] at mem
  have closed : (productions {} nt).all (fun r => r.rhs.all unitAtom) = true := by
    unfold unitOnly at unit; split at unit <;> first | rfl | contradiction
  exact ⟨by intro e;subst nt;contradiction,List.all_eq_true.mp closed _ mem⟩

theorem no_class (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) (safe : body.all unitAtom) :
    d.forest.any isCharacterClass = false := by
  induction d with
  | done => rfl
  | word | token | noLT | skip | take => contradiction
  | look _ _ ih => exact ih (Bool.and_eq_true_iff.mp safe).2
  | char _ _ ih | chars _ _ ih => exact ih (Bool.and_eq_true_iff.mp safe).2
  | call mem _ sub _ tail left right =>
    obtain ⟨head,after⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨ne,ok⟩ := inherit main mem head
    have l := left ok
    rw [Derivation.forest,List.any_cons,right after,Bool.or_false]
    unfold isCharacterClass Node.contains
    rw [folded,Node.children,Node.symbol]
    simp [ne]
    simpa [isCharacterClass,Node.contains] using l

theorem plain (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (unit : unitOnly nt = true)
    (d : Chart.D c ρ r.rhs ts rest) :
    isCharacterClass (.production nt part ρ d.forest) = false := by
  obtain ⟨ne,ok⟩ := inherit main mem unit
  unfold isCharacterClass Node.contains
  rw [folded,Node.children,Node.symbol]
  simp [ne]
  simpa [isCharacterClass,Node.contains] using no_class main d ok

theorem char_value {m : Mode} (u : hasEitherUnicodeFlag m = true)
    (ok : Decoded x) : (classCharacter m x).isSome = true := by
  obtain ⟨p,h⟩ := ok
  have size : p.val < (if m == .bmp then 65536 else 1114112) := by
    cases m <;> first | contradiction | exact p.isLt
  simp only [classCharacter,h,Option.bind_eq_bind,Option.bind_some,Mode.ofValue,dite_eq_left size];rfl

theorem modeU (k : Context) : hasEitherUnicodeFlag (mode k) = true := by
  unfold mode;split <;> rfl

private def one (ns : List Atom) := match ns with
  | [.chars [_]] => true
  | _ => false

private theorem reserved (mem : r ∈ productions c .ClassSetReservedPunctuator)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest) :
    Decoded (.production .ClassSetReservedPunctuator part ρ d.forest) := by
  have h : rulesClassSetReservedPunctuator.all (fun r => one r.rhs) = true := rfl
  have hit := List.all_eq_true.mp h _ mem
  change ∃ p : CodePoint, (do
    let [x] := spelling part | none
    return x) = some p.val
  rw [← List.append_cancel_right d.forest_span]
  unfold one at hit
  split at hit <;> try contradiction
  rename_i e
  generalize part ++ rest = start at d
  generalize r.rhs = rhs at e d
  subst rhs
  cases d with
  | @chars _ _ _ _ _ ps read tail =>
    cases tail
    have size : ps.length = 1 := by rw [← List.length_map (f := Fin.val),read];rfl
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp size
    exact ⟨p,rfl⟩

theorem primitive (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (d : Chart.D c ρ r.rhs (part ++ rest) rest)
    (tag : nt = .SourceCharacter ∨ nt = .ClassSetReservedPunctuator ∨ nt = .CharacterEscape) :
    Scalar (.production nt part ρ d.forest) := by
  refine ⟨?_,plain main mem (by rcases tag with rfl|rfl|rfl <;> rfl) d⟩
  rcases tag with rfl|rfl|rfl
  · change _ ∈ rulesSourceCharacter at mem
    cases List.mem_singleton.mp mem
    obtain ⟨p,h⟩ := Inverse.source d
    have span := List.append_cancel_right d.forest_span
    rw [h,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
    rw [h,←span]
    exact ⟨p,rfl⟩
  · exact reserved mem d
  exact character main mem d

end Ecma262.RegExp.Reader.Leaf
