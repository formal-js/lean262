module

public import Ecma262.RegExp.Reader.Escape.Mixed.Sequence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar PatternGrammar Context
set_option maxRecDepth 4096

variable {k : Context} {s : Shape} {tree : Node} {m : Mode}

theorem Represents.no_names (h : Represents k tree s) : captureNames tree = some [] := by
  have no : locatedNodes .GroupSpecifier tree = [] := h.free []
  rw [captureNames,namedGroups,no];rfl

theorem Represents.shape_eq (h : Represents k tree s) : shape k.annex tree = some s := h.meaning _ _

theorem aligned {slots : Slots} {candidate : Node} (host : slots.annexB = k.annex)
    (a : Represents k slots.pattern s) (b : Represents k candidate s) :
    Aligned slots candidate := by
  refine .inr (.inr ⟨a.counted.trans b.counted.symm,a.no_names.trans b.no_names.symm,.inl ?_⟩)
  rw [host,a.shape_eq,b.shape_eq];exact ⟨rfl,rfl⟩

def Fits (m : Mode) (p : CodePoint) := p.val < (if m == .bmp then 65536 else 1114112)

private theorem compiler_one (rec : Record m) (p : CodePoint) (size : Fits m p) :
    ∃ matcher, (operand p).denote rec .forward = some matcher := by
  unfold operand
  split
  · exact ⟨_,rfl⟩
  · split
    · rename_i anchor
      rcases anchor with h|h <;> rw [h] <;> exact ⟨_,rfl⟩
    · change ∃ matcher, characterMatcher (d := .forward) rec p.val = some matcher
      unfold Fits at size
      rw [characterMatcher,dite_eq_left size]
      exact ⟨_,rfl⟩

theorem compiler_sequence (rec : Record m) (ps : Source) (size : ∀ p ∈ ps, Fits m p) :
    ∃ matcher, (sequence ps).denote rec .forward = some matcher := by
  suffices all : ∀ before, (∃ term, (sequence before).denote rec .forward = some term) →
      ∃ matcher, (sequence (before ++ ps)).denote rec .forward = some matcher from
    all [] ⟨_,rfl⟩
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro before ok
    obtain ⟨first,e⟩ := ok
    obtain ⟨next,f⟩ := compiler_one rec p (size p (.head _))
    have matchers : ∃ term, (sequence (before ++ [p])).denote rec .forward = some term := by
      rw [sequence_snoc,Shape.denote,e,f]
      exact ⟨matchSequence first next,rfl⟩
    simpa using ih (fun q mem => size q (.tail _ mem)) _ matchers

theorem compiled {ps} (rep : Represents k tree (sequence ps)) (rec : Record m)
    (size : ∀ p ∈ ps, Fits m p) : ∃ matcher, compile tree k.annex rec = some matcher := by
  obtain ⟨fn,ok⟩ := compiler_sequence rec ps size
  obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp rep.shape_eq
  refine ⟨compilePattern rec fn,?_⟩
  rw [compile,compileSubpattern,x.property rec .forward,eq,ok];rfl

abbrev points (s flags : JSString) := text s (hasEitherUnicodeFlag (modeOf flags))

theorem fits (s flags : JSString) : ∀ p ∈ points s flags, Fits (modeOf flags) p := by
  change ∀ p ∈ text s (hasEitherUnicodeFlag (modeOf flags)), Fits (modeOf flags) p
  cases modeOf flags with
  | bmp =>
    intro p mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact u.isLt
  | unicode | unicodeSets => exact fun p _ => p.isLt

abbrev setup (annex : Bool) (flags : JSString)
    (main : (annex && !(flags.val.contains 117 || flags.val.contains 118)) = false) : Context :=
  ⟨annex,flags.val.contains 117 || flags.val.contains 118,flags.val.contains 118,main⟩

/-- Available in main-grammar BMP mode and in both Unicode modes, also
when Annex B is enabled for a Unicode pattern. -/
structure Flags (annex : Bool) (flags : JSString) : Prop where
  valid : validFlags flags = true
  distinct : ¬(flags.val.contains 117 && flags.val.contains 118) = true
  main : (annex && !(flags.val.contains 117 || flags.val.contains 118)) = false

abbrev Flags.context {a : Bool} {f : JSString} (h : Flags a f) := setup a f h.main

variable {src flags : JSString} {annex : Bool}

theorem plain_parses (h : Flags annex flags) (ok : Admits src.val) :
    ∃ tree, Escape.parses ⟨src,flags,tree,annex⟩ src tree ∧
      Represents h.context tree (sequence (points src flags)) := by
  have built := assemble (k := h.context) (fun p => [p]) (plain h.context) (points src flags)
    (simple_points ok _)
  have ident (xs : Source) : xs.flatMap (fun p => [p]) = xs := by
    induction xs <;> simp_all
  rw [ident] at built
  obtain ⟨node,accepted,rep⟩ := accepted_alt built
  refine ⟨node,?_,rep⟩
  change success annex (points src flags) _ _ node
  rw [success,ite_eq_right h.distinct,ite_eq_right (by simpa using h.main)]
  exact accepted

theorem ready_input (h : Flags annex flags) (ok : Admits src.val) :
    ∃ tree, Ready ⟨src,flags,tree,annex⟩ ∧ Represents h.context tree (sequence (points src flags)) := by
  obtain ⟨tree,p,rep⟩ := plain_parses h ok
  exact ⟨tree,⟨h.valid,p,compiled rep _ (fits src flags),[],rep.no_names⟩,rep⟩

theorem escaped_parses (h : Flags annex flags) (ok : Admits src.val) (fits) :
    ∃ candidate, success annex (points (escaped src fits) flags)
        (flags.val.contains 117) (flags.val.contains 118) candidate ∧
      Represents h.context candidate (sequence (points src flags)) := by
  have built := assemble (k := h.context) chunk (escaped_term h.context) (points src flags)
    (simple_points ok _)
  obtain ⟨node,accepted,rep⟩ := accepted_alt built
  refine ⟨node,?_,rep⟩
  rw [points,text_escape,success,ite_eq_right h.distinct,ite_eq_right (by simpa using h.main)]
  exact accepted

theorem display_capable {slots : Slots} (h : Flags slots.annexB slots.flags)
    (ok : Admits slots.source.val) (nonempty : slots.source.val ≠ []) (fits)
    (rep : Represents h.context slots.pattern (sequence (points slots.source slots.flags))) :
    CanDisplay slots (escaped slots.source fits) := by
  obtain ⟨tree,pass,result⟩ := escaped_parses h ok fits
  exact ⟨lexical ok nonempty fits h.valid,tree,pass,aligned rfl rep result⟩

theorem constructive (h : Flags annex flags) (ok : Admits src.val)
    (fits : (src.val.flatMap emit).length < 2^53) :
    ∃ tree, Ready ⟨src,flags,tree,annex⟩ ∧
      ∀ budget, (displayPattern ⟨src,flags,tree,annex⟩ budget).isSome = true := by
  obtain ⟨tree,valid,rep⟩ := ready_input h ok
  refine ⟨tree,valid,fun budget => ?_⟩
  by_cases empty : src.val = []
  · exact (displayPattern_empty _ budget (Subtype.ext empty)).mpr valid
  · exact (displayPattern_iff ..).mpr ⟨valid,escaped src fits,suggested ok empty fits,
      display_capable h ok empty fits rep⟩

end Ecma262.RegExp.Reader.Respell.Mixed
