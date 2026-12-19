module

public import Ecma262.RegExp.Reader.Escape.Periodic.Grouped.Pattern
public import Ecma262.RegExp.Reader.Escape.Periodic.Grouped.Legacy
public import Ecma262.RegExp.Reader.Escape.Quantified

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar PatternGrammar Grouped
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

/-- Insert a noncapturing group with an exact quantifier around an
ordered Alternative. The decimal spelling is generated for every
natural number, independently of limits on ECMAScript String values. -/
theorem grouped_accepted {k : Mixed.Context} {xs ps : Source} (body : Mixed.Alt k xs ps) (n : Nat) :
    ∃ tree, accepted k.annex k.unicode k.sets true (Grouped.text xs n) tree ∧
      countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] ∧
      shape k.annex tree = some (.sequence .empty
        (.quantified (.modified [] [] (Mixed.sequence ps)) (some 0) (some ⟨n,some n,true⟩) 0)) := by
  obtain ⟨atom,read,meaning⟩ := group_read body
  obtain ⟨q,quantified,valid,compiled⟩ := quantify k n
  obtain ⟨d,ordered,eq⟩ := read_pattern read quantified
  have clean := clean_pattern (xs := xs) (n := n) meaning.toClean valid
  have noNames : locatedNodes .GroupSpecifier (pat xs n atom q k) = [] := clean.free []
  refine ⟨_,⟨0,d,ordered_recursively _ ordered,eq,clean.counted.symm,valid_pattern clean⟩,
    clean.counted,?_,pattern_shape meaning compiled⟩
  rw [captureNames,namedGroups,noNames];rfl

theorem grouped_pattern {xs ps : Source} (body : Mixed.Alt bmp xs ps) (n : Nat) :
    ∃ tree, ParsePattern false (Grouped.text xs n) false false (some tree) ∧
      countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] ∧
      shape false tree = some (.sequence .empty
        (.quantified (.modified [] [] (Mixed.sequence ps)) (some 0) (some ⟨n,some n,true⟩) 0)) :=
  grouped_accepted body n

theorem grouped_parse {body : Units} {ps : Source}
    (alt : Mixed.Alt bmp (body.map UTF16.single) ps) (n : Nat) :
    ∃ tree, ParsePattern false ((grouped body n).map UTF16.single) false false (some tree) ∧
      countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] ∧
      shape false tree = some (.sequence .empty
        (.quantified (.modified [] [] (Mixed.sequence ps)) (some 0) (some ⟨n,some n,true⟩) 0)) := by
  have points : (grouped body n).map UTF16.single = Grouped.text (body.map UTF16.single) n := by
    simp only [grouped,Grouped.text,groupText,Slashes.braces,Slashes.numeral,List.map_append,List.append_assoc]
    rfl
  rw [points]
  exact grouped_pattern alt n

/-- All Pattern goal modes, including the Annex B BMP first pass
with its own ordered ExtendedAtom and Term alternatives. -/
theorem pair_parse_modes (n : Nat) (a u v : Bool) (ok : ¬(u && v) = true) :
    ∃ tree, ParsePattern a (pairPoints n) u v (some tree) ∧
      countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] ∧
      shape a tree = some (.sequence .empty
        (.quantified (.modified [] [] (Mixed.sequence [8232,8233])) (some 0) (some ⟨n,some n,true⟩) 0)) := by
  by_cases main : (a && !(u || v)) = false
  · let k : Mixed.Context := ⟨a,u || v,v,main⟩
    have pair : Mixed.Alt k [92,117,50,48,50,56,92,117,50,48,50,57] [8232,8233] :=
      Mixed.snoc (Mixed.snoc (Mixed.empty_alt k) (Mixed.unicodeTerm k 56 (.inl rfl)))
        (Mixed.unicodeTerm k 57 (.inr rfl))
    obtain ⟨tree,read,count,names,meaning⟩ := grouped_accepted pair n
    refine ⟨tree,?_,count,names,meaning⟩
    rw [ParsePattern,success,ite_eq_right ok,main]
    exact read
  · cases a <;> cases u <;> cases v <;> first | contradiction | exact Legacy.parse n

/-- Parse the two Unicode escapes under the ordinary BMP grammar.
No Unicode flags, Annex B extensions or named capture sites are needed. -/
theorem pair_parse (n : Nat) :
    ∃ tree, ParsePattern false (pairPoints n) false false (some tree) ∧
      countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] ∧
      shape false tree = some (.sequence .empty
        (.quantified (.modified [] [] (Mixed.sequence [8232,8233])) (some 0) (some ⟨n,some n,true⟩) 0)) :=
  pair_parse_modes n false false false (by decide)

end Ecma262.RegExp.Reader.Respell.Periodic
