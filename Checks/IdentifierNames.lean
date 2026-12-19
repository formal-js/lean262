import Ecma262.Grammar.IdentifierNames
import Ecma262.Grammar.Chart.LexicalTotal

namespace Checks.IdentifierNames
open Ecma262 Ecma262.Grammar Ecma262.Grammar.IdentifierNames

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- For any two lexical derivations, equality on representable tokens is
exact equality of the unguarded IdentifierCodePoints values. -/
theorem exact {xs ys : Source} {c c' : Config} {s t : JSString}
    (d : Parse c .IdentifierName [] (input xs)) (e : Parse c' .IdentifierName [] (input ys))
    (x : identifierStringValue (root d) = some s) (y : identifierStringValue (root e) = some t) :
    s = t ↔ codePoints (root d) = codePoints (root e) := by
  obtain ⟨ps,a⟩ := decoded d
  obtain ⟨qs,b⟩ := decoded e
  obtain ⟨ok,_⟩ := a.representable.mp ⟨s,x⟩
  obtain ⟨good,_⟩ := b.representable.mp ⟨t,y⟩
  rw [a.raw,b.raw,Option.some.injEq]
  exact same_string d e ((a.result _).mpr ⟨rfl,ok⟩) ((b.result _).mpr ⟨rfl,good⟩) x y

theorem no_surrogate {xs ps : Source} (d : Parse c .IdentifierName [] (input xs))
    (ok : identifierCodePoints (root d) = some ps) (p : CodePoint) (mem : p ∈ ps) :
    ¬ (55296 ≤ p.val ∧ p.val < 57344) := by
  have := ((name_iff d _).mp ok).2.scalar p mem
  omega

theorem combining (c : Config) :
    ∃ (d : Parse c .IdentifierName [] (input [233]))
      (e : Parse c .IdentifierName [] (input [101,769])),
      identifierCodePoints (root d) = some [233] ∧
      identifierCodePoints (root e) = some [101,769] ∧
      codePoints (root d) ≠ codePoints (root e) := by
  have single : Allowed [233] := ⟨rfl,by simp⟩
  have pair : Allowed [101,769] := ⟨rfl,by intro q h; cases List.mem_singleton.mp h; rfl⟩
  obtain ⟨d,a⟩ := single.replacement c
  obtain ⟨e,b⟩ := pair.replacement c
  refine ⟨d,e,a,b,?_⟩
  rw [((name_iff d _).mp a).1.raw,((name_iff e _).mp b).1.raw]
  decide

theorem supplementary (c : Config) :
    ∃ d : Parse c .IdentifierName [] (input [0x10400]),
      identifierStringValue (root d) = some ⟨[0xd801,0xdc00],by decide⟩ := by
  have valid : Allowed [0x10400] := ⟨rfl,by simp⟩
  obtain ⟨d,ok⟩ := valid.replacement c
  exact ⟨d,(string_iff ok).mpr rfl⟩

/-- Differentiate a lexical mismatch, an early error after decoding,
and a successful checked name in the executable parser. -/
private def check (xs : Source) : Option (Option Source × Option Source) := do
  let d ← (Chart.totalParse {} .IdentifierName [] (input xs)).val
  return (codePoints (root d),identifierCodePoints (root d))

#guard check [36,95,36] == some (some [36,95,36],some [36,95,36])
#guard check [92,117,48,48,54,49] == some (some [97],some [97])
#guard check [92,117,123,49,48,52,48,48,125] == some (some [0x10400],some [0x10400])
#guard check [92,117,123,48,48,48,48,48,48,54,49,125] == some (some [97],some [97])
#guard check [92,117,48,48,51,48] == some (some [48],none)
#guard check [97,92,117,48,48,51,48] == some (some [97,48],some [97,48])
#guard check [92,117,68,56,48,48] == some (some [0xd800],none)
#guard check [97,92,117,68,56,48,49,92,117,68,67,48,48] ==
  some (some [97,0xd801,0xdc00],none)
#guard check [92,117,123,49,49,48,48,48,48,125] == none
#guard check [92,117,123,125] == none
#guard check [8204] == none
#guard check [95,8204,8205] == some (some [95,8204,8205],some [95,8204,8205])
#guard check [233] != check [101,769]

end Checks.IdentifierNames
