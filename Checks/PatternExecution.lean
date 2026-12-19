import Ecma262.Runtime.PatternAudit

namespace Checks.PatternExecution
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.PatternGrammar
open Ecma262.Runtime Ecma262.Runtime.PatternAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 2200

def capturedDot := input [40,46,41]

/-- Real syntax for (.) in all three grammar modes. -/
def parsed (unicode sets : Bool) : Parse (config false unicode true 1) .Pattern
    (arguments unicode sets true) capturedDot := by
  iterate 2 refine Derivation.call (part := capturedDot) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := capturedDot) (ts := [])
    (r := ⟨[],[.call .Alternative [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups],
      .call .Term [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := capturedDot) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl ?_
  refine Derivation.call (part := capturedDot) (ts := [])
    (r := ⟨[],[.call .Atom [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := capturedDot) (ts := [])
    (r := ⟨[],[.chars [40],.opt (.call .GroupSpecifier [.pass .UnicodeMode]),
      .call .Disjunction [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups],
      .chars [41]],.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  refine .chars (ps := [40]) (ts := input [46,41]) rfl (.skip ?_)
  refine Derivation.call (part := input [46]) (ts := input [41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [41]) (ts := []) rfl .done)
  refine Derivation.call (part := input [46]) (ts := input [41])
    (r := ⟨[],[.call .Alternative [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups],
      .call .Term [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := input [46,41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl ?_
  refine Derivation.call (part := input [46]) (ts := input [41])
    (r := ⟨[],[.call .Atom [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [46]) (ts := input [41])
    (r := ⟨[],[.chars [46]],.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .chars (ps := [46]) (ts := input [41]) rfl .done

theorem accepted_dot (unicode sets : Bool) :
    accepted false unicode sets true [40,46,41] (root (parsed unicode sets)) := by
  refine ⟨1,parsed unicode sets,ordered_recursively _ ?_,rfl,?_,?_⟩
  · repeat' first | exact True.intro | refine And.intro ?_ ?_ | exact fun h => False.elim (Bool.false_ne_true h)
  all_goals cases sets <;> cases unicode <;> decide +kernel

def sample : JSString := ⟨[0xD800,0xD834,0xDD1E,0xDC00],by decide⟩

def dot (mods : JSString) : Slots :=
  ⟨lit "(.)",mods, root (parsed (mods.val.contains 117 || mods.val.contains 118)
    (mods.val.contains 118)), false⟩

theorem parse_examples :
    ParsePattern false [40,46,41] false false (some (dot (lit "dy")).pattern) ∧
    ParsePattern false [40,46,41] true false (some (dot (lit "duy")).pattern) ∧
    ParsePattern false [40,46,41] false true (some (dot (lit "dvy")).pattern) :=
  ⟨accepted_dot false false, accepted_dot true false,accepted_dot true true⟩

theorem music_and_lone_surrogates :
    text sample false = [0xD800,0xD834,0xDD1E,0xDC00] ∧
    text sample true = [0xD800,0x1D11E,0xDC00] := by decide +kernel

theorem width_changes :
    RegExp.matchAt (dot (lit "dy")) sample 1 = some (some ⟨2,[some ⟨1,2⟩]⟩) ∧
    RegExp.matchAt (dot (lit "duy")) sample 1 = some (some ⟨3,[some ⟨1,3⟩]⟩) ∧
    RegExp.matchAt (dot (lit "dvy")) sample 1 = some (some ⟨3,[some ⟨1,3⟩]⟩) := by
  simp only [← Executable.Total.matchAt_eq]
  decide +kernel

theorem unpaired :
    RegExp.matchAt (dot (lit "duy")) sample 0 = some (some ⟨1,[some ⟨0,1⟩]⟩) ∧
    RegExp.matchAt (dot (lit "dvy")) sample 3 = some (some ⟨4,[some ⟨3,4⟩]⟩) := by
  simp only [← Executable.Total.matchAt_eq]
  decide +kernel

/-- On the second half of the pair the matched substring and the dot
capture differ. The capture encodes the full character. -/
theorem from_inside :
    RegExp.matchAt (dot (lit "duy")) sample 2 = some (some ⟨3,[some ⟨1,3⟩]⟩) ∧
    getMatchString sample ⟨2,3⟩ = .done ⟨[0xDD1E],by decide⟩ ∧
    getMatchString sample ⟨1,3⟩ = .done ⟨[0xD834,0xDD1E],by decide⟩ := by
  refine ⟨?_,rfl,rfl⟩
  rw [← Executable.Total.matchAt_eq]
  decide +kernel

def parsedEmpty : Parse (config false true true 0) .Pattern (arguments true false true) [] := by
  iterate 3 refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .done

def sticky : Slots := ⟨JSString.empty,lit "uy",root parsedEmpty,false⟩

theorem accepted_empty :
    ParsePattern false (text sticky.source true) true false (some sticky.pattern) := by
  refine ⟨0,parsedEmpty,ordered_recursively _ ?_,rfl,rfl,rfl⟩
  repeat' first | exact True.intro | refine And.intro ?_ ?_ | exact fun h => False.elim (Bool.false_ne_true h)

/-- lastIndex 2 lies inside the pair at code units 1 and 2. The empty
pattern matches at the pair's input index and ends at offset 1. -/
theorem inside_pair :
    RegExp.matchAt sticky sample 2 = some (some ⟨1,[]⟩) := by
  rw [← Executable.Total.matchAt_eq]
  decide +kernel

/-- The reported start is the start of the pair, offset 1, which is also
the end. Result construction receives an ordered empty match record, so
the hypothesis of reversed_no_success cannot hold here. -/
theorem reported_start : sticky.start sample 2 = 1 := by decide

theorem not_reversed : ¬ (⟨1,[]⟩ : MatchResult).stop < sticky.start sample 2 := by decide

open RegExpInstances

def music : JSString := ⟨[0xD834,0xDD1E],by decide⟩

/-- Run RegExpCreate and then RegExpBuiltinExec to completion with the
actual intrinsic prototype lookup, allocation, parse and all result writes.
Both the whole match and capture 1 are the complete G clef. -/
theorem full_execution {h : Heap} {obj arr : ObjectId} {ctor : Cell}
    (caller r : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    (live : h.objects r.regExpConstructor = some ctor) (code : ctor.flavor = .builtin .regExpCtor)
    (own : ctor.base.own (key "prototype") =
      some ⟨.data (.object r.regExpProto) false,false,false⟩)
    (fresh : h.objects obj = none) (free : h.objects arr = none) (diff : arr ≠ obj) :
    let d := ecmaDispatch caller opts host policy
    ∃ heap last,
      Runs d h (regExpCreate r (.string (lit "(.)")) (.string (lit "u"))) heap (.ok obj) ∧
      Runs d heap (regExpBuiltinExec r obj music) last (.ok (some arr)) ∧
      last.objects arr = some (Output.output r music 0 music music) := by
  intro d
  have body {α} (m : Method α) :
      d.body h.contexts r.regExpConstructor ctor m =
        builtinBody r.regExpConstructor ctor .regExpCtor m opts := by
    simp only [d,ecmaDispatch,runtimeDispatch,code]
  have read : Runs d h (invoke r.regExpConstructor (.own (key "prototype"))) h
      (.ok (some ⟨.data (.object r.regExpProto) false,false,false⟩)) := by
    rw [StringInstances.invoke_iff (p := .done (ctor.base.own (key "prototype")))
      live (body (.own _)),own]
    exact .done
  have get : Runs d h (Runtime.get r.regExpConstructor (key "prototype")) h
      (.ok (.object r.regExpProto)) := by
    unfold Runtime.get
    rw [StringInstances.invoke_iff (p := ordinaryGet _ _ _) live (body (.get _ _))]
    exact Runs.bind_normal read .done
  have selected : Runs d h
      (getPrototypeFromConstructor r r.regExpConstructor Realm.regExpProto) h (.ok r.regExpProto) :=
    Runs.bind_normal get .done
  let tree := root (parsed true false)
  have parsedU : Parsed r (lit "(.)") (lit "u") (some tree) :=
    (PatternSyntaxAudit.Unicode.parse_iff false r.browser (src := [40,46,41])
      (u := true) (v := false) rfl (some tree)).mp (accepted_dot true false)
  have eq : RegExp.matchAt ⟨lit "(.)",lit "u",tree,r.browser⟩ music 0 =
      some (some ⟨2,[some ⟨0,2⟩]⟩) := by
    rw [← Executable.Total.matchAt_eq]
    cases r.browser <;> unfold tree <;> decide +kernel
  obtain ⟨create,last,ran,answer⟩ :=
    single_capture caller opts host policy selected fresh free diff (by decide +kernel)
      parsedU rfl rfl (by unfold tree; decide +kernel) (by unfold tree; decide +kernel) eq
  exact ⟨_,last,create,ran,answer⟩

end Checks.PatternExecution
