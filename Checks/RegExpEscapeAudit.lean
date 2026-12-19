import Ecma262.Runtime.RegExpEscapeAudit.Bounds
import Ecma262.Runtime.RegExpEscapeAudit.Unicode

namespace Checks.RegExpEscapeAudit
open Ecma262 Runtime RegExpEscapeAudit RegExpPublic
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r caller : Realm} {h : Heap} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option «Sort».Policy}
local notation "dispatch" => ecmaDispatch caller opts host policy

/-- A lone high, then the smallest supplementary pair, then a lone
low. The A is already past the initial position. -/
def mixed : JSString := ⟨[0xd800,0xd800,0xdc00,0xdc01,65],by decide⟩
def escaped : JSString :=
  ⟨[92,117,100,56,48,48,0xd800,0xdc00,92,117,100,99,48,49,65],by decide⟩

theorem mixed_units : RegExp.escape mixed = escaped.val := by decide

theorem mixed_public (live : Installed r h) (recv : Value) (tail : List Value) :
    Runs dispatch h (publicCall r recv (.string mixed :: tail)) h (.ok (.string escaped)) ∧
    UTF16.wellFormed mixed = false ∧ UTF16.wellFormed escaped = true ∧
    recover escaped.val = some mixed.val := by
  have step : Runs dispatch h (publicCall r recv (.string mixed :: tail)) h
      (.ok (.string escaped)) := (success_iff live).mpr ⟨rfl,mixed_units.symm⟩
  obtain ⟨_,scalar,inverse,_⟩ := returns live step
  exact ⟨step,by decide,scalar,inverse⟩

/-- ECMAScript excludes NEXT LINE and MONGOLIAN VOWEL SEPARATOR and
includes ZERO WIDTH NO-BREAK SPACE in its white space production. -/
theorem separators :
    RegExp.escape ⟨[0x85,0x180e,0xfeff,0xa0,0x1680,0x202f,0x3000,0x200b],by decide⟩ =
      [0x85,0x180e] ++ (lit "\\ufeff\\xa0\\u1680\\u202f\\u3000").val ++ [0x200b] := by decide

theorem class_set_punctuation :
    RegExp.escape (lit "0&&--!!||//__") =
      (lit "\\x30\\x26\\x26\\x2d\\x2d\\x21\\x21\\|\\|\\/\\/__").val := by decide

theorem leading_rule (c : Grammar.Config) :
    Spells c true (UTF16.stringToCodePoints (lit "a1+Z"))
      (lit "\\x611\\+Z").val :=
  (escape_iff (s := lit "a1+Z")).mpr (by decide)

theorem literal_backslash :
    RegExp.escape (lit "\\uD800") ≠ RegExp.escape ⟨[0xd800],by decide⟩ := by
  rw [Ne,injective]
  decide

theorem highest :
    RegExp.escape ⟨[0xdbff,0xdfff,0xffff],by decide⟩ = [0xdbff,0xdfff,0xffff] := by decide

theorem no_coercion (live : Installed r h) (obj fresh : ObjectId) (room : h.objects fresh = none)
    (extra : Value) :
    Runs dispatch h (publicCall r (.object obj) [.object obj,extra])
      (h.set fresh (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object fresh))) :=
  (rejected live (by intro bad; cases bad)).mpr ⟨_,room,rfl,rfl⟩

theorem maximum_guarantee (live : Installed r h) :
    (∀ s : JSString, s.val.length = 1501199875790165 →
      ∃ f out, Runs dispatch h (publicCall r .null [.string s]) f out) ∧
    ¬(∀ s : JSString, s.val.length = 1501199875790166 →
      ∃ f out, Runs dispatch h (publicCall r .null [.string s]) f out) := by
  constructor
  · exact (guarantee live _ (by decide)).mpr (by decide)
  · rw [guarantee live _ (by decide)]
    decide

end Checks.RegExpEscapeAudit
