module

public import Ecma262.Runtime.RegExpEscapeAudit.Hex
public import Ecma262.Grammar.Notation.OneOf
public import Ecma262.Grammar.TriviaAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open RegExp RegExp.Escape Grammar Grammar.Notation UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {p : CodePoint} {u : Unit16} {c : Config}

private theorem member {nt : NT} {words : List (List Nat)}
    (defn : OneOf nt .chars words) :
    lexical c nt [p] [] ↔ [p.val] ∈ words :=
  finite_text (left := [p]) (tail := []) (one_of_rules c defn)

theorem alphabet :
    lexical c .AsciiLetter [p] [] ↔ 65 ≤ p.val ∧ p.val ≤ 90 ∨ 97 ≤ p.val ∧ p.val ≤ 122 := by
  rw [member .asciiLetter]
  have eq : letters "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ" =
      (List.range' 97 26 ++ List.range' 65 26).map (fun n => [n]) := by decide
  rw [eq]
  simp [List.mem_range'_1]
  omega

theorem decimal : lexical c .DecimalDigit [p] [] ↔ 48 ≤ p.val ∧ p.val ≤ 57 := by
  rw [member .decimal]
  have eq : letters "0123456789" = (List.range' 48 10).map (fun n => [n]) := by decide
  rw [eq]
  simp [List.mem_range'_1]
  omega

theorem first_iff :
    initialAlphaNumeric p = true ↔ lexical c .DecimalDigit [p] [] ∨ lexical c .AsciiLetter [p] [] := by
  rw [alphabet,member .decimal]
  have eq : DecimalDigit = letters "0123456789" := by decide
  simp [initialAlphaNumeric,eq,or_assoc]

theorem first_range (yes : initialAlphaNumeric p = true) :
    16 ≤ p.val ∧ p.val ≤ 255 := by
  rw [first_iff (c := {}),alphabet,decimal] at yes
  omega

def delimiter (p : CodePoint) := SyntaxCharacter.contains [p.val] || p.val == 47

theorem delimiter_iff :
    delimiter p = true ↔ lexical c .SyntaxCharacter [p] [] ∨ p.val = 47 := by
  rw [member .syntaxChar]
  simp [delimiter,show SyntaxCharacter = letters "^$\\.*+?()[]{}|" by decide]

theorem delimiter_range (yes : delimiter p = true) :
    p.val ≤ 127 ∧ p.val ≠ 117 ∧ p.val ≠ 120 ∧
      p.val ∉ [102,110,114,116,118] := by
  simp [delimiter,SyntaxCharacter] at yes
  rcases yes with h|h <;> simp <;> omega

/-- Match exactly the five rows in ControlEscape Code Point Values.
The grammar's other string escapes (in particular b) do not occur. -/
theorem table : control p.val = some u ↔
    lexical c .ControlEscape [single u] [] ∧ characterEscape u.val = p.val := by
  rw [member .control]
  have eq : letters "fnrtv" = [[102],[110],[114],[116],[118]] := by decide
  rw [eq]
  simp only [List.mem_cons,List.not_mem_nil,List.cons.injEq,single,and_true,or_false]
  constructor
  · intro h
    unfold Escape.control at h
    split at h <;> cases h <;> simp_all [characterEscape] <;> decide
  · rintro ⟨alt,maps⟩
    rw [←maps]
    rcases alt with a|a|a|a|a <;> rw [a] <;>
      simp [characterEscape,Escape.control,Fin.ext_iff,a] <;> decide

theorem control_range (yes : control p.val = some u) :
    9 ≤ p.val ∧ p.val ≤ 13 ∧ u.val ∈ [102,110,114,116,118] := by
  unfold Escape.control at yes
  split at yes <;> cases yes <;> simp_all <;> decide

def punctuators : JSString :=
  ⟨(lit ",-=<>#&!%:;@~'`").val ++ [34],by decide⟩

theorem punctuator_iff :
    otherPunctuators.contains p.val = true ↔ p ∈ stringToCodePoints punctuators := by
  have spell : (stringToCodePoints punctuators).map Fin.val = otherPunctuators := by decide
  rw [List.contains_iff_mem,←spell,List.mem_map]
  exact ⟨fun ⟨q,h,eq⟩ => Fin.ext eq ▸ h,fun h => ⟨_,h,rfl⟩⟩

def surrogate (p : CodePoint) := 55296 ≤ p.val ∧ p.val < 57344

theorem surrogate_iff :
    surrogate p ↔ ∃ u : Unit16, (lead u ∨ trail u) ∧ p.val = u.val := by
  constructor
  · intro h
    unfold surrogate at h
    exact ⟨⟨p.val,by omega⟩,by unfold lead trail; dsimp; omega,rfl⟩
  · rintro ⟨u,h,eq⟩
    unfold lead trail at h
    unfold surrogate
    omega

def protect (p : CodePoint) :=
  otherPunctuators.contains p.val || NumericText.white p.val ||
    decide (55296 ≤ p.val ∧ p.val < 57344)

theorem protect_iff :
    protect p = true ↔ p ∈ stringToCodePoints punctuators ∨
      lexical c .WhiteSpace [p] [] ∨ lexical c .LineTerminator [p] [] ∨ surrogate p := by
  have ws := (TriviaAudit.regexp_space c .unicode false p p rfl []).2
  change NumericText.white p.val = true ↔ _ at ws
  simp only [protect,Bool.or_eq_true,punctuator_iff,ws,decide_eq_true_eq,surrogate,or_assoc]

theorem protect_range (yes : protect p = true) (none : control p.val = Option.none) :
    16 ≤ p.val ∧ p.val < 65536 := by
  have not_control : p.val ≠ 9 ∧ p.val ≠ 10 ∧ p.val ≠ 11 ∧ p.val ≠ 12 ∧ p.val ≠ 13 := by
    unfold Escape.control at none
    split at none <;> simp_all
  simp [protect,otherPunctuators,NumericText.white] at yes
  omega

end Ecma262.Runtime.RegExpEscapeAudit
