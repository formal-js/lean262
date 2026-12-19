module

public import Ecma262.RegExp.Reader.Escape.Ready

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell
open Grammar

private theorem point_sequence {xs : Units}
    (letters : xs.all [100,103,105,109,115,117,118,121].contains = true) :
    (UTF16.scan xs).map UTF16.Read.point = xs.map UTF16.single := by
  induction xs using UTF16.scan.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 u v tail yes _ =>
    have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp letters).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    exfalso
    have ge := yes.1.1
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert ge <;> decide
  | case4 u v tail no ih =>
    simp only [UTF16.scan,no,↓reduceDIte,List.map_cons,UTF16.readOne,
      ih (Bool.and_eq_true_iff.mp letters).2]

private theorem mapped_contains (xs : Units) (u : Unit16) :
    (xs.map UTF16.single).contains (UTF16.single u) = xs.contains u := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  exact ⟨fun ⟨_,m,eq⟩ => (show _ = u from Fin.ext (congrArg (fun p : CodePoint => p.val) eq)) ▸ m,
    fun h => ⟨u,h,rfl⟩⟩

theorem flag_compatibility {flags : JSString} (ok : validFlags flags = true) :
    literalFlagsValid (UTF16.stringToCodePoints flags) = true ∧
    (UTF16.stringToCodePoints flags).contains 117 = flags.val.contains 117 ∧
    (UTF16.stringToCodePoints flags).contains 118 = flags.val.contains 118 := by
  obtain ⟨distinct,letters⟩ := Bool.and_eq_true_iff.mp ok
  unfold UTF16.stringToCodePoints
  rw [point_sequence letters]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,mapped_contains _ 117,mapped_contains _ 118⟩
  · apply List.all_eq_true.mpr
    intro p h
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp h
    have val := List.contains_iff_mem.mp (List.all_eq_true.mp letters u mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at val
    rcases val with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · apply decide_eq_true
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun a eq => a (Fin.ext (congrArg (fun p : CodePoint => p.val) eq))) (of_decide_eq_true distinct)

theorem roundtrip (s : JSString) : (UTF16.stringToCodePoints s).flatMap UTF16.encode = s.val := by
  rw [UTF16.stringToCodePoints,List.flatMap_map]
  exact UTF16.scan_roundtrip _

theorem literal_compatibility {slots : Slots} {out : JSString} {tree : Node}
    (ok : validFlags slots.flags = true) :
    literalPattern slots.annexB (UTF16.stringToCodePoints out)
        (UTF16.stringToCodePoints slots.flags) (some tree) ↔ Escape.parses slots out tree := by
  obtain ⟨_,u,v⟩ := flag_compatibility ok
  unfold literalPattern Escape.parses
  simp only [u,v,literalPatternText,patternInRange,roundtrip,text,modeOf,decide_eq_true out.property,
    Bool.or_true,true_and]
  by_cases i : slots.flags.val.contains 118 <;> by_cases j : slots.flags.val.contains 117 <;>
    simp only [i,j,↓reduceIte] <;> rfl

/-- The two grammars use different input conversions. A certified
display really is a valid literal, yields the exact same UTF-16 code
units and flags when evaluated, and accepts the exhibited pattern
tree under the literal's own early-error rule. -/
theorem displayed_literal {slots : Slots} {out : JSString} (ok : EscapePattern slots out) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (input ([47] ++
        UTF16.stringToCodePoints out ++ [47] ++ UTF16.stringToCodePoints slots.flags)),
      isValidRegularExpressionLiteral slots.annexB (root d) ∧
      (root d).regExpLiteral = some (out,slots.flags) ∧
      ∃ tree, literalPattern slots.annexB (UTF16.stringToCodePoints out)
          (UTF16.stringToCodePoints slots.flags) (some tree) ∧
        captureNames tree = captureNames slots.pattern ∧
        ∀ s i, matchAt slots s i = matchAt {slots with source := out,pattern := tree} s i := by
  obtain ⟨flags,_,⟨d,body,tail⟩,tree,parse,⟨fn,old,new⟩,names,given,other⟩ := ok
  have text : literalText (root d) =
      some (UTF16.stringToCodePoints out,UTF16.stringToCodePoints slots.flags) := by
    unfold bodyText at body
    unfold flagText at tail
    obtain ⟨⟨x,y⟩,eq,ex⟩ := Option.map_eq_some_iff.mp body
    rw [eq] at tail
    exact eq.trans (congrArg some (Prod.ext ex (Option.some.inj tail)))
  have valid := (literal_compatibility flags).mpr parse
  refine ⟨d,⟨_,_,text,(flag_compatibility flags).1,tree,valid⟩,?_,tree,valid,
    other.trans given.symm,fun s i => ?_⟩
  · simp only [Node.regExpLiteral,text,roundtrip,fromUnits,
      dite_eq_left out.property,dite_eq_left slots.flags.property,pure,bind,Option.bind]
  · change compile tree slots.annexB {slots with source := out,pattern := tree}.record = some fn at new
    simp only [matchAt,old,new]

end Ecma262.RegExp.Reader.Respell
