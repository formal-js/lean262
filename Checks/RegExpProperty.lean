import Ecma262.RegExp.Property

namespace Checks.RegExpProperty
open Ecma262.RegExp Ecma262.RegExp.Property.Data
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem canonical_script_alias : unicodeMatchProperty .unicode (spelling "scx") =
    some (spelling "Script_Extensions") := by decide +kernel

theorem canonical_binary_alias : unicodeMatchProperty .unicodeSets (spelling "space") =
    some (spelling "White_Space") := by decide +kernel

theorem strict_casing : unicodeMatchProperty .unicode (spelling "Scx") = none := by decide +kernel

theorem no_unlisted_property :
    unicodeMatchProperty .unicodeSets (spelling "Block") = none := by decide +kernel

theorem script_value : unicodeMatchPropertyValue (spelling "Script_Extensions") (spelling "Xpeo") =
    some (spelling "Old_Persian") := by decide +kernel

theorem old_alias : unicodeMatchPropertyValue (spelling "Script") (spelling "Qaai") =
    some (spelling "Inherited") := by decide +kernel

theorem no_loose_matching : unicodeMatchPropertyValue (spelling "Script") (spelling "Old Persian") =
    none := by decide +kernel

theorem no_lone_script : Property.parse .unicode (spelling "Greek") = none := by decide +kernel

theorem no_binary_equals : Property.parse .unicodeSets (spelling "Emoji=Yes") = none := by decide +kernel

theorem gc_lone_digit : Property.parse .unicode (spelling "digit") =
    some (.loneCategory (spelling "Decimal_Number")) := by decide +kernel

theorem explicit_category : Property.parse .unicodeSets (spelling "gc=Lu") =
    some (.named (spelling "General_Category") (spelling "Uppercase_Letter")) := by decide +kernel

theorem no_legacy (text : List Nat) (ic neg : Bool) : propertyEscape .bmp ic neg text = none := rfl

theorem no_string_u :
    Property.parse .unicode (spelling "Basic_Emoji") = none := by decide +kernel

theorem negative_string (text : List Nat) (ic : Bool) (m : Mode)
    (has : propertyMayContainStrings text = true) : propertyEscape m ic true text = none := by
  unfold propertyEscape
  cases Property.parse m text <;> simp [has]

theorem negated_only_characters (text : List Nat) (ic : Bool) (m : Mode)
    (s : CharSet m) (compiled : propertyEscape m ic true text = some s) : s.onlyCharacters := by
  unfold propertyEscape at compiled
  cases parsed : Property.parse m text <;> simp [parsed] at compiled
  rename_i expr
  have result := compiled.2
  cases raw : Property.compile m ic expr <;> simp [raw] at result
  subst s
  exact complement_only _ _

theorem surrogate_category :
    (category (spelling "Surrogate")).any (· 0xD800) = true := by decide +kernel

theorem last_codepoint :
    (category (spelling "Unassigned")).any (· 0x10FFFF) = true ∧
    (binary (spelling "Noncharacter_Code_Point")).any (· 0x10FFFF) = true ∧
    (binary (spelling "Assigned")).any (· 0x10FFFF) = false := by decide +kernel

theorem script_replacement :
    (script (spelling "Common")).any (· 0x30FC) = true ∧
    (extensions (spelling "Common")).any (· 0x30FC) = false ∧
    (extensions (spelling "Hiragana")).any (· 0x30FC) = true ∧
    (extensions (spelling "Katakana")).any (· 0x30FC) = true := by decide +kernel

theorem latin_fallback : (extensions (spelling "Latin")).any (· 65) = true := by decide +kernel

theorem zwj_sequence :
    (emoji (spelling "RGI_Emoji")).any (· [0x1F469,0x200D,0x1F4BB]) = true ∧
    (emoji (spelling "RGI_Emoji")).any (· [0x1F469,0x200D]) = false := by decide +kernel

theorem keycap_sequence :
    (emoji (spelling "Emoji_Keycap_Sequence")).any (· [0x23,0xFE0F,0x20E3]) = true ∧
    (emoji (spelling "Emoji_Keycap_Sequence")).any (· [0x23,0x20E3]) = false := by decide +kernel

theorem hiragana_extension_escape :
    let s := (propertyEscape .unicode false false (spelling "scx=Hira")).getD (.empty _)
    s.contains 0x30FC := by
  exact script_replacement.2.2.1

theorem rgi_string_escape :
    let s := (propertyEscape .unicodeSets false false (spelling "RGI_Emoji")).getD (.empty _)
    s.mem [0x1F469,0x200D,0x1F4BB] := by
  have parsed : Property.parse .unicodeSets (spelling "RGI_Emoji") =
      some (.strings (spelling "RGI_Emoji")) := by decide +kernel
  have hit := zwj_sequence.1
  cases query : emoji (spelling "RGI_Emoji") with
  | none => simp [query] at hit
  | some test =>
    simp only [query,Option.any_some] at hit
    simp only [propertyEscape,parsed,Property.compile,query,Option.bind_some,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,bind,pure]
    exact hit

theorem lone_category_returns_directly (value : List Nat) (predicate : Nat → Bool)
    (found : category value = some predicate) :
    Property.compile .unicodeSets true (.loneCategory value) =
      some (Property.characters .unicodeSets predicate) := by
  simp [Property.compile,found]

theorem explicit_category_folds (value : List Nat) (predicate : Nat → Bool)
    (found : category value = some predicate) :
    Property.compile .unicodeSets true (.named (spelling "General_Category") value) =
      some ((Property.characters .unicodeSets predicate).image (canonicalize .unicodeSets true)) := by
  simp [Property.compile,Property.namedCharacters,found]
  rfl

theorem combined_category :
    (category (spelling "Cased_Letter")).any (· 0x1C5) = true ∧
    (category (spelling "Cased_Letter")).any (· 0x5D0) = false ∧
    (category (spelling "Letter")).any (· 0x5D0) = true := by decide +kernel

theorem empty_script_is_valid :
    (Property.parse .unicode (spelling "sc=Hrkt")).isSome = true ∧
    (script (spelling "Katakana_Or_Hiragana")).isSome = true ∧
    (script (spelling "Katakana_Or_Hiragana")).any (· 0x30FC) = false := by decide +kernel

end Checks.RegExpProperty
