import Ecma262.RegExp.PatternSyntaxAudit

namespace Checks.PatternSyntaxAudit
open Ecma262 Grammar RegExp RegExp.PatternSyntaxAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def points (s : String) : Source :=
  s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩

def read (s : String) (annex u v : Bool) :=
  (Reader.totalRead annex (points s) u v).val

theorem answer (s : String) (a u v : Bool) :
    (read s a u v).isSome = true ↔ ∃ t, ParsePattern a (points s) u v (some t) :=
  read_iff ..

theorem accepted_tree {s : String} {tree : Node} (got : read s true false true = some tree) :
    ParsePattern false (points s) false true (some tree) ∧
      Every (Aligned true true true) tree ∧ validGroupNames tree = true := by
  have yes := (Reader.totalRead true (points s) false true).property
  unfold read at got
  rw [got] at yes
  exact ⟨(Unicode.parse_iff true false rfl _ _).mp yes,aligned yes,(checks yes).2.1⟩

theorem no_bmp_atom (yes : ParsePattern true src false false (some tree)) :
    ¬Below tree (.production .Atom ts env xs) := by
  intro visit
  have on := (aligned yes _ visit).1
  contradiction

theorem no_separators (yes : ParsePattern a src u v (some tree)) :
    ¬Below tree (.production .NumericLiteralSeparator ts env xs) := by
  intro visit
  have on := (aligned yes _ visit).1
  contradiction

theorem v_never_legacy (yes : ParsePattern a src false true (some tree)) :
    ¬Below tree (.production .NonemptyClassRanges ts env xs) := by
  intro visit
  exact Bool.noConfusion (class_range (aligned yes _ visit)).1

theorem no_quantified_lookahead (yes : ParsePattern a src true false (some tree)) :
    ¬Below tree (.production .QuantifiableAssertion ts env xs) := by
  intro visit
  exact Bool.noConfusion (web_only yes visit (by decide)).2.1

theorem no_bmp_sets (yes : ParsePattern a src false false (some tree)) :
    ¬Below tree (.production .ClassIntersection ts env xs) := by
  intro visit
  exact Bool.noConfusion (sets_only yes visit (by decide)).2

/-- Only the outer BMP grammar may allow quantified lookaheads.
Lookbehind cannot be quantified in either grammar. -/
def webOnly (s : String) :=
  (read s true false false).isSome && (read s false false false).isNone &&
  (read s true true false).isNone && (read s true false true).isNone

#guard webOnly "(?=a)+"
#guard webOnly "[\\d-a]"
#guard webOnly "\\c"
#guard webOnly "]"
#guard (read "(?<=a)?" true false false).isNone
#guard (read "{1,2}" true false false).isNone
#guard (read "a{2,1}" true false false).isNone
#guard (read "\\k" true false false).isSome
#guard (read "(?<x>)\\k" true false false).isNone
#guard (read "\\k<x>(?<x>)" true false false).isSome
#guard (read "\\2()()" true false false).any (·.contains .DecimalEscape)
#guard (read "\\2()" true false false).any (·.contains .LegacyOctalEscapeSequence)
#guard (read "[a&&b]" true false true).any (·.contains .ClassIntersection)
#guard (read "[a&&b]" true true false).any (·.contains .NonemptyClassRanges)
#guard (read "[a&&&b]" true false true).isNone
#guard (read "[a--b]" true false true).any (·.contains .ClassSubtraction)
#guard (read "[\\q{ab}]" true false true).any (·.contains .ClassStringDisjunction)
#guard (read "[^\\q{ab}]" true false true).isNone
#guard (read "[^\\q{a}]" true false true).isSome
#guard (read "\\p{RGI_Emoji}" true false true).isSome
#guard (read "\\p{RGI_Emoji}" true true false).isNone
#guard (read "\\P{RGI_Emoji}" true false true).isNone
#guard (read "\\uD800\\uDC00" true true false).any (·.contains .HexTrailSurrogate)
#guard (read "" false true true).isNone

end Checks.PatternSyntaxAudit
