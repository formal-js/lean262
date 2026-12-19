module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteTailOutput

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace Tail

variable {xs ys : Source} {slots : Slots} {source flags : JSString} {annex : Bool} {tree : Node}

/-- Extend the disjunction theorem to suffixes containing any lexical
escapes and slashes already protected by lexical character classes.
The test is purely on code points, without a second input parser. -/
structure Admitted (s : JSString) (xs ys : Source) : Prop where
  split : UTF16.stringToCodePoints s = xs ++ 124 :: ys
  first : Flat xs
  affected : ¬ Clear xs
  legal : UnicodeDisplay.good .outside (ys.map Fin.val) = true

theorem candidate (h : Admitted slots.source xs ys) (uni : Unicode slots.flags)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (valid : validFlags slots.flags = true)
    (size : (propose false slots.source.val).length < 2^53) :
    UTF16.stringToCodePoints (proposed slots.source size) = xs.flatMap chunk ++ 124 :: ys ∧
      CanDisplay slots (proposed slots.source size) := by
  let k := context slots.annexB slots.flags
  have yes : accepted k.annex k.unicode k.sets true (UTF16.stringToCodePoints slots.source)
      slots.pattern := (accepted_iff uni parsed _ _).mp parsed
  have fork : Fork slots.pattern xs ys := by
    obtain ⟨_,d,_,eq,_⟩ := yes
    rw [← eq]
    exact Bar.fork (c := cfgN k _) k.main d h.first (by rw [h.split])
  have closed := UnicodeDisplay.main_closed (UnicodeDisplay.main_of_unicode uni) parsed
  rw [h.split] at closed
  have printed := text h.split h.first (legal_suffix h.first h.legal closed) size
  obtain ⟨n,x,y,top,_,old,right,count,good⟩ := invert (k := k) yes fork h.first
  obtain ⟨z,built,new⟩ := assemble _ (escaped_term k) xs h.first
  have rel : Rewrite k x z := ⟨old.toClean,new.toClean,_,old,new⟩
  rw [top] at count good
  have accepts := rebuild built right good count rel
  refine ⟨printed,?_,_,(accepted_iff uni parsed _ _).mpr (printed.symm ▸ accepts),
    rel.aligned top rfl (Domain.present uni parsed)⟩
  apply (UnicodeDisplay.literal_iff _ valid).mpr
  · rw [printed];exact visible_output h.first h.legal
  · rw [printed]
    obtain ⟨_,d,_⟩ := accepts
    exact UnicodeDisplay.closed (c := cfgN k _) k.main d

theorem selected (h : Admitted slots.source xs ys) (uni : Unicode slots.flags)
    (ok : Ready slots) (size : (propose false slots.source.val).length < 2^53) (budget : Nat) :
    (display slots budget).map Subtype.val = some (proposed slots.source size) := by
  have no : ¬ Escape.literal slots.source slots.flags := by
    intro literal
    have yes := UnicodeDisplay.necessary literal
    rw [h.split] at yes
    exact unprintable h.first h.affected yes
  have nonempty : slots.source.val.isEmpty = false := by
    have eq := h.split
    by_cases e : slots.source.val = []
    · simp [UTF16.stringToCodePoints,e,UTF16.scan] at eq
    simp [e]
  have order : ∃ rest, candidates slots.source none = slots.source :: proposed slots.source size :: rest := by
    rw [candidates,pointwise,nonempty]
    simp only [Bool.false_eq_true,↓reduceIte,List.filterMap_cons]
    rw [fromUnits,dite_eq_left size]
    exact ⟨_,rfl⟩
  obtain ⟨_,order⟩ := order
  have pass := (candidate h uni ok.parsed ok.flags size).2
  exact display_iff.mpr (.inl (displayOrCompact_of_display (pick_second ok order no pass budget)))

/-- Either the executable compiler has a matcher and the first
pointwise spelling is selected, or no spelling satisfies EscapePattern.
The size condition is measured on that exact proposed spelling. -/
theorem reader {readBudget : Nat} (h : Admitted source xs ys) (uni : Unicode flags)
    (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (size : (propose false source.val).length < 2^53) (budget next : Nat) :
    let s : Slots := ⟨source,flags,tree,annex⟩
    let out := proposed source size
    ((Executable.compiled s).isSome = true ∧
      UTF16.stringToCodePoints out = xs.flatMap chunk ++ 124 :: ys ∧
      EscapePattern s out ∧
      (display s budget).map Subtype.val = some out ∧
      (display s next (some out)).map Subtype.val = some out) ∨
    ((Executable.compiled s).isSome = false ∧ ∀ candidate, ¬ EscapePattern s candidate) := by
  let s : Slots := ⟨source,flags,tree,annex⟩
  have domain := congrArg Option.isSome (Executable.compiled_eq s)
  rw [Option.isSome_map] at domain
  cases compiled : (Executable.compiled s).isSome with
  | false =>
    refine .inr ⟨compiled,?_⟩
    intro out cert
    have yes := domain.trans (Option.isSome_iff_exists.mpr (Ready.necessary cert).compiled)
    rw [compiled] at yes
    contradiction
  | true =>
    have ok := UnicodeDisplay.initialized valid (UnicodeDisplay.read found)
      (Option.isSome_iff_exists.mp (domain.symm.trans compiled))
    obtain ⟨e,pass⟩ := candidate h uni ok.parsed ok.flags size
    have fresh := selected h uni ok size budget
    exact .inl ⟨compiled,e,pass.sound ok,fresh,display_reuse fresh⟩

end Tail

end Ecma262.RegExp.Reader.UnicodeRewrite
