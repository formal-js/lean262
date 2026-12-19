import Ecma262.RegExp.CharSet

namespace Checks.RegExpCharSet
open Ecma262 Ecma262.RegExp Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem bmp_bound : Mode.bmp.ofValue 0x10000 = none := by decide

theorem astral_allowed : ((Mode.unicode.ofValue 0x1D11E).map Fin.val) = some 0x1D11E := by decide

theorem long_s : canonicalize .bmp true 0x17F = 0x17F ∧
    canonicalize .unicode true 0x17F = 115 ∧
    canonicalize .unicodeSets true 0x17F = 115 := by decide

theorem kelvin : wordCharacter .bmp true 0x212A = false ∧
    wordCharacter .unicode true 0x212A = true ∧
    wordCharacter .unicode false 0x212A = false := by decide

theorem simple_not_full : simpleCaseFolding 0x1E9E = 0xDF ∧
    simpleCaseFolding 0xDF = 0xDF ∧ canonicalize .bmp true 0xDF = 0xDF := by decide

theorem non_turkic : simpleCaseFolding 0x49 = 0x69 ∧ simpleCaseFolding 0x130 = 0x130 :=
  by decide

theorem word_boundary : isWordChar .unicode true [0x212A] 0 = true ∧
    isWordChar .unicode true [0x212A] 1 = false ∧
    isWordChar .bmp true [0x212A] 0 = false := by decide

theorem white_space : (spaceCharacters .unicode).contains 0xFEFF ∧
    (spaceCharacters .bmp).contains 0x2028 ∧ ¬(spaceCharacters .unicodeSets).contains 0x200B := by
  simp [spaceCharacters,NumericText.white]
  decide

theorem reserved : classSetReservedPunctuator 38 = true ∧
    classSetSyntaxCharacter 45 = true ∧ classSetReservedPunctuator 45 = true ∧
    classSetReservedDouble 38 38 = true ∧ classSetReservedDouble 38 37 = false ∧
    classSetReservedDouble 36 36 = true ∧ classSetReservedPunctuator 36 = false := by decide

theorem fold_sequence :
    (maybeSimpleCaseFolding true (.string [65,0x212A,0x1E9E])).mem [97,107,0xDF] := by
  refine ⟨[65,0x212A,0x1E9E],rfl,?_⟩
  decide

theorem fold_empty (s : CharSet .unicodeSets) :
    (maybeSimpleCaseFolding true s).mem [] ↔ s.mem [] := by
  constructor
  · rintro ⟨xs,h,eq⟩
    cases xs with
    | nil => exact h
    | cons => contradiction
  · exact fun h => ⟨[],h,rfl⟩

theorem complement_universe :
    ¬(characterComplement true (.empty .unicodeSets)).contains 65 ∧
    (characterComplement true (.empty .unicodeSets)).contains 97 ∧
    (characterComplement true (.empty .unicode)).contains 65 := by
  refine ⟨fun h => ?_,⟨?_,id⟩,⟨True.intro,id⟩⟩
  · have neq : simpleCaseFolding 65 ≠ 65 := by decide
    exact neq h.1
  · show simpleCaseFolding 97 = 97
    decide

theorem complement_cannot_match_empty (ic : Bool) (s : CharSet .unicodeSets) :
    ¬(characterComplement ic s).mem [] := by
  intro h
  have := complement_only ic s [] h
  contradiction

theorem complement_cannot_match_pair (ic : Bool) (s : CharSet .unicodeSets) (x y : CodePoint) :
    ¬(characterComplement ic s).mem [x,y] := by
  intro h
  have := complement_only ic s [x,y] h
  exact (by decide : (2 : Nat) ≠ 1) this

theorem intersect_whole_sequences (xs ys : List CodePoint) (h : xs ≠ ys) :
    (CharSet.string xs ∩ CharSet.string ys) = ∅ := by
  apply CharSet.ext
  intro zs
  change (zs = xs ∧ zs = ys) ↔ False
  exact ⟨fun p => h (p.1.symm.trans p.2), False.elim⟩

theorem remove_sequence (s : CharSet .unicodeSets) (xs : List CodePoint) :
    ¬(s.subtract (.string xs)).mem xs :=
  fun h => h.2 rfl

theorem digit_not_single : ¬(digitCharacters .bmp).exactlyOne := by
  rintro ⟨a,h⟩
  have lo : (digitCharacters .bmp).contains 48 := ⟨by decide,by decide⟩
  have hi : (digitCharacters .bmp).contains 57 := ⟨by decide,by decide⟩
  rw [h,CharSet.contains_singleton] at lo hi
  exact (by decide : (48 : Mode.bmp.Character) ≠ 57) (lo.trans hi.symm)

theorem annex_b_dash (s : CharSet .bmp) :
    (characterRangeOrUnion (digitCharacters .bmp) s).contains 45 := by
  rw [legacy_range_fallback _ _ (fun p => digit_not_single p.1)]
  exact .inr (.inr (CharSet.contains_singleton _ _ |>.mpr rfl))

/-- A ClassString with the reserved escaped punctuator and backspace.
The actual grammar, including terminal boundaries, determines both values. -/
def escaped : Parse {} .ClassString [] (input [92,38,92,98]) := by
  refine Derivation.call (part := input [92,38,92,98]) (ts := [])
    (r := ⟨[],[.call .NonEmptyClassString []],.always⟩) (.tail _ (.head _))
    (by simp) ?_ rfl .done
  refine Derivation.call (part := input [92,38,92,98]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [92,38]) (ts := input [92,98])
    (r := ⟨[],[.chars [92],.call .ClassSetReservedPunctuator []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.chars (ps := [92]) (ts := input [38,92,98]) rfl ?_) rfl (.take ?_)
  · refine Derivation.call (part := input [38]) (ts := input [92,98])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .chars (ps := [38]) (ts := input [92,98]) rfl .done
  · refine Derivation.call (part := input [92,98]) (ts := [])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [92,98]) (ts := [])
      (r := ⟨[],[.chars [92,98]],.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl (.skip .done)
    exact .chars (ps := [92,98]) (ts := []) rfl .done

theorem compile_escaped : compileClassSetString (root escaped) = some [38,8] := by rfl

def emptyString : Parse {} .ClassString [] [] := by
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl .done

theorem compile_empty : compileClassSetString (root emptyString) = some [] := by rfl

def vFlags : List Argument := [.on .UnicodeMode,.on .UnicodeSetsMode]

def invertedEmpty (args : List Argument) :
    Parse {} .CharacterClass args (input [91,94,93]) := by
  refine Derivation.call (part := input [91,94,93]) (ts := [])
    (r := ⟨[],[.chars [91,94],.call .ClassContents [.pass .UnicodeMode,.pass .UnicodeSetsMode],
      .chars [93]],.always⟩) (.tail _ (.head _)) (by simp)
    (.chars (ps := [91,94]) (ts := input [93]) rfl ?_) rfl .done
  refine Derivation.call (part := []) (ts := input [93]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.chars (ps := [93]) (ts := []) rfl .done)

theorem negative_v_class (ic : Bool) :
    compileCharacterClass .unicodeSets ic (root (invertedEmpty vFlags)) =
      some ⟨characterComplement ic (.empty .unicodeSets),false⟩ := by rfl

theorem negative_u_class (ic : Bool) :
    compileCharacterClass .unicode ic (root (invertedEmpty [.on .UnicodeMode])) =
      some ⟨.empty .unicode,true⟩ := by rfl

/-- The full v-mode grammar path for the class [\q{}]. -/
def qEmpty : Parse {} .CharacterClass vFlags (input [91,92,113,123,125,93]) := by
  refine Derivation.call (part := input [91,92,113,123,125,93]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp)
    (.chars (ps := [91]) (ts := input [92,113,123,125,93]) rfl (.look rfl ?_)) rfl .done
  refine Derivation.call (part := input [92,113,123,125]) (ts := input [93])
    (r := ⟨[(.UnicodeSetsMode,true)],[.call .ClassSetExpression []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp [bindArgs,vFlags]) ?_ rfl
      (.chars (ps := [93]) (ts := []) rfl .done)
  refine Derivation.call (part := input [92,113,123,125]) (ts := input [93])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [92,113,123,125]) (ts := input [93])
    (r := ⟨[],[.call .ClassSetOperand [],.opt (.call .ClassUnion [])],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [92,113,123,125]) (ts := input [93])
    (r := ⟨[],[.call .ClassStringDisjunction []],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.skip .done)
  refine Derivation.call (part := input [92,113,123,125]) (ts := input [93])
    (r := ⟨[],_,.always⟩) (.head _) (by simp)
    (.chars (ps := [92,113,123]) (ts := input [125,93]) rfl ?_) rfl .done
  refine Derivation.call (part := []) (ts := input [125,93]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [125]) (ts := input [93]) rfl .done)
  refine Derivation.call (part := []) (ts := input [125,93]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl .done

theorem empty_string_not_empty_set :
    compileCharacterClass .unicodeSets false (root qEmpty) =
      some ⟨.string [],false⟩ ∧ (CharSet.string []).mem [] ∧ ¬(CharSet.empty .unicodeSets).mem [] := by
  exact ⟨by rfl,rfl,id⟩

theorem empty_string_under_ignore_case :
    compileCharacterClass .unicodeSets true (root qEmpty) =
      some ⟨maybeSimpleCaseFolding true (.string []),false⟩ := by rfl

end Checks.RegExpCharSet
