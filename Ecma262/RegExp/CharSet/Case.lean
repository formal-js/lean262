module

public import Ecma262.RegExp.CharSet.Base
public import Ecma262.RegExp.CharSet.Folding
public import Ecma262.Grammar.CaseMapping

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp

/-- A single code unit is uppercased in isolation. The replacement is
usable only if its UTF-16 encoding has exactly one code unit, and a
non-ASCII input may not be canonicalized to an ASCII code unit. -/
def canonicalizeBMP (c : Unit16) : Unit16 :=
  let cp : CodePoint := ⟨c.val, Nat.lt_trans c.isLt (by decide)⟩
  match (Grammar.CaseMapping.upper cp).flatMap UTF16.encode with
  | [u] => if c.val ≥ 128 ∧ u.val < 128 then c else u
  | _ => c

def canonicalize : (m : Mode) → Bool → m.Character → m.Character
  | _,false,c => c
  | .bmp,true,c => canonicalizeBMP c
  | .unicode,true,c => simpleCaseFolding c
  | .unicodeSets,true,c => simpleCaseFolding c

def allCharacters : (m : Mode) → Bool → CharSet m
  | .unicodeSets,true => .characters (fun c => simpleCaseFolding c = c)
  | _,_ => .characters (fun _ => True)

def maybeSimpleCaseFolding {m : Mode} (ignoreCase : Bool) (s : CharSet m) : CharSet m :=
  if m == .unicodeSets && ignoreCase then s.image (canonicalize m true) else s

def characterComplement {m : Mode} (ignoreCase : Bool) (s : CharSet m) : CharSet m :=
  (allCharacters m ignoreCase).subtract s

def asciiWord (n : Nat) : Bool :=
  decide (48 ≤ n ∧ n ≤ 57 ∨ 65 ≤ n ∧ n ≤ 90 ∨ n = 95 ∨ 97 ≤ n ∧ n ≤ 122)

def wordCharacter (m : Mode) (ignoreCase : Bool) (c : m.Character) : Bool :=
  asciiWord c.val || asciiWord (canonicalize m ignoreCase c).val

def wordCharacters (m : Mode) (ignoreCase : Bool) : CharSet m :=
  .characters (fun c => wordCharacter m ignoreCase c = true)

def isWordChar (m : Mode) (ignoreCase : Bool) (input : List m.Character) (e : Int) : Bool :=
  if e < 0 then false else input[e.toNat]?.any (wordCharacter m ignoreCase)

theorem allCharacters_only (m : Mode) (ic : Bool) : (allCharacters m ic).onlyCharacters := by
  cases m <;> cases ic <;> exact CharSet.characters_only _

theorem complement_only {m : Mode} (ic : Bool) (s : CharSet m) :
    (characterComplement ic s).onlyCharacters :=
  fun xs h => allCharacters_only m ic xs h.1

theorem complement_mem {m : Mode} (ic : Bool) (s : CharSet m) (xs : List m.Character) :
    (characterComplement ic s).mem xs ↔ (allCharacters m ic).mem xs ∧ ¬s.mem xs := Iff.rfl

theorem wordCharacters_mem (m : Mode) (ic : Bool) (c : m.Character) :
    (wordCharacters m ic).contains c ↔
      asciiWord c.val = true ∨
        (asciiWord c.val = false ∧ asciiWord (canonicalize m ic c).val = true) := by
  simp [wordCharacters,wordCharacter]
  cases asciiWord c.val <;> simp

theorem legacy_no_ascii_crossing (c : Unit16) (h : c.val ≥ 128) :
    (canonicalizeBMP c).val ≥ 128 := by
  simp only [canonicalizeBMP]
  split
  · split <;> omega
  · exact h

private theorem ascii_upper_word :
    ∀ x : Fin 128, asciiWord (canonicalizeBMP ⟨x.val,Nat.lt_trans x.isLt (by decide)⟩).val =
      asciiWord x.val := by decide

/-- The extra characters in WordCharacters can occur only with both
Unicode matching and case-insensitive matching. -/
theorem no_extra_word {m : Mode} (ic : Bool) (c : m.Character)
    (h : hasEitherUnicodeFlag m = false ∨ ic = false) :
    wordCharacter m ic c = asciiWord c.val := by
  rcases h with legacy | rfl
  · cases m with
    | unicode | unicodeSets => contradiction
    | bmp =>
      cases ic with
      | false => simp [wordCharacter,canonicalize]
      | true =>
        by_cases ascii : c.val < 128
        · have upper : asciiWord (canonicalizeBMP c).val = asciiWord c.val :=
            ascii_upper_word ⟨c.val,ascii⟩
          simp [wordCharacter,canonicalize,upper]
        · have large := legacy_no_ascii_crossing c (by omega)
          have absent : asciiWord (canonicalizeBMP c).val = false := by
            simp only [asciiWord, decide_eq_false_iff_not]
            omega
          simp [wordCharacter,canonicalize,absent]
  · simp [wordCharacter,canonicalize]

theorem isWordChar_left (m : Mode) (ic : Bool) (xs : List m.Character) :
    isWordChar m ic xs (-1) = false := rfl

theorem isWordChar_right (m : Mode) (ic : Bool) (xs : List m.Character) :
    isWordChar m ic xs xs.length = false := by simp [isWordChar]

end Ecma262.RegExp
