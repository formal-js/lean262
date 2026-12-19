module

public import Ecma262.RegExp.Reader.Escape.LeafClassNodes

@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite EscapedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {k : Context} {tree : Node} {n : Nat} {src : Source}
    {slots : Slots} {source flags : JSString} {annex : Bool}

theorem all_sets (u : k.unicode = true)
    (parsed : accepted k.annex k.unicode k.sets true src tree) :
    Available k.annex (mode k) tree := by
  obtain ⟨n,d,_,rfl,_,ok⟩ := parsed
  have set : bindArgs (cfgN k n) (fun _ => false) k.flags .UnicodeSetsMode = k.sets := by
    cases k with | mk _ y z _ => cases y <;> cases z <;> rfl
  have pass : [Atom.call .Pattern k.flags].all (Leaf.route k.sets false false) = true := by
    cases k with | mk _ y z _ => cases y <;> cases z <;> first | rfl | contradiction
  have all : ∀ x ∈ d.forest, checks k (root d) (countLeftCapturingParensWithin (root d)) x = true := by
    rw [Reader.root_forest]
    intro x m
    cases List.mem_singleton.mp m
    generalize input src = raw at d
    cases d with | call _ _ _ _ tail => cases tail; exact checked set ok
  exact (class_forest (c := cfgN k n) k.main d rfl pass all).2 _ (by rw [Reader.root_forest];exact .head _)

/-- Every accepted /u or /v Pattern has a matcher in the model. This
holds independently of the display spelling, the size of the proposal
and the availability of a printable original. -/
theorem unicode_compiles (u : Unicode slots.flags)
    (parsed : Escape.parses slots slots.source slots.pattern) :
    (Executable.compiled slots).isSome = true := by
  let k := context slots.annexB slots.flags
  have ok := all_sets (k := k) rfl ((accepted_iff u parsed _ _).mp parsed)
  have actual : mode k = modeOf slots.flags := by
    unfold mode modeOf
    simp only [k,context]
    unfold Unicode at u
    split <;> first | rfl | (split <;> first | rfl | simp_all)
  rw [actual] at ok
  exact compile_sets u parsed ok

theorem initialized (u : Unicode slots.flags) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern) : Ready slots := by
  have h := congrArg Option.isSome (Executable.compiled_eq slots)
  rw [Option.isSome_map,unicode_compiles u parsed] at h
  exact UnicodeDisplay.initialized valid parsed (Option.isSome_iff_exists.mp h.symm)

/-- For every successful parse in either Unicode mode, the exact source
identity criterion no longer requires a separate compiler-domain check. -/
theorem identity {readBudget : Nat} (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (budget : Nat) (prior : Option JSString) :
    (display ⟨source,flags,tree,annex⟩ budget prior).map Subtype.val = some source ↔
      UnicodeDisplay.visible (UTF16.stringToCodePoints source) = true ∧
        (prior = none ∨ prior = some source) :=
  UnicodeDisplay.unchanged (UnicodeDisplay.main_of_unicode (slots := ⟨source,flags,tree,annex⟩) u)
    (initialized u valid (UnicodeDisplay.read found)) budget prior

/-- Arbitrary groups, escapes and nested set expressions. Only a raw
line terminator inside a class or exceeding the exact proposal length
limit is excluded. No compilation or additional grammar inputs. -/
theorem all_display {readBudget : Nat} (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (clean : classesClean tree = true) (fits : (propose false source.val).length < 2^53)
    (budget next : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    let out := spellingFor source fits
    (Executable.compiled slots).isSome = true ∧
      EscapePattern slots out ∧
      (display slots budget).map Subtype.val = some out ∧
      (display slots next (some out)).map Subtype.val = some out ∧
      ∃ t, Escape.parses slots out t ∧ captureNames tree = captureNames t ∧
        ∀ s i, (Executable.run slots s i).map Subtype.val =
          (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  have yes := unicode_compiles u (UnicodeDisplay.read found)
  exact ⟨yes,(EscapedRewrite.reader u valid found clean fits budget next).mp yes⟩

end Ecma262.RegExp.Reader.Leaf
