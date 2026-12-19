module

public import Ecma262.Runtime.PatternAudit.Execution
public import Ecma262.Runtime.ContainerIterators.Output
public import Ecma262.Runtime.RegExpReplaceAudit.Match
public import Ecma262.Runtime.RegExpInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PatternAudit
open RegExp ContainerIterators StandardConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m : Mode} {s : JSString} {i count : Nat} {result : MatchResult} {slots : Slots}
  {δ : Dispatch} {r : Realm} {h final : Heap} {id : ObjectId}

theorem capture_bounds (c : CaptureRange (characters m s).length) :
    matchBounds s (record m s c) = true := by
  exact decide_eq_true ⟨monotone _ _ c.ordered c.bounded,bounded _ _ c.bounded⟩

/-- The string and the array pair are recovered from the very same interval. -/
theorem capture_string (c : CaptureRange (characters m s).length) :
    ∃ text, getMatchString s (record m s c) = .done text ∧
      text.val = segment m s c.start c.stop := by
  refine ⟨StringFn.interval s (offset m s c.start) (offset m s c.stop),?_,
    slice _ _ _ _ c.ordered c.bounded⟩
  simp only [getMatchString, capture_bounds c, ↓reduceIte]
  rfl

def numberAt (m : Mode) (s : JSString) (i : Nat) : Value := .number (.ofInt (offset m s i))

theorem capture_pair (c : CaptureRange (characters m s).length) (fresh : h.objects id = none)
    (caller r : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy) :
    let a := numberAt m s c.start
    let b := numberAt m s c.stop
    Runs (ecmaDispatch caller opts host policy) h (getMatchIndexPair r s (record m s c))
      (pairHeap r h id a b) (.ok id) ∧
      Array.Contents r.arrayProto 2 [a,b] (pairCell r a b) := by
  simp only [getMatchIndexPair, capture_bounds c, ↓reduceIte]
  exact pair (TemplateAudit.ecma caller opts host policy) fresh r _ _

/-- A participating group is a substring of the original input at the
converted offsets. Unmatched groups remain absent at the same ordinal. -/
theorem Hit.group (w : Hit m s i count result) (j : Nat) (inRange : j < count) :
    (w.state.captures[j]? = some none ∧ result.captures[j]? = some none) ∨
    ∃ c text, w.state.captures[j]? = some (some c) ∧
      result.captures[j]? = some (some (record m s c)) ∧
      getMatchString s (record m s c) = .done text ∧
      text.val = segment m s c.start c.stop := by
  rw [w.capture_at, List.getElem?_eq_getElem (by rw [w.size]; exact inRange)]
  have bound : j < w.state.captures.length := by rw [w.size]; exact inRange
  cases w.state.captures[j] with
  | none => exact .inl ⟨rfl,rfl⟩
  | some c =>
    obtain ⟨text,run,slice⟩ := capture_string (m := m) (s := s) c
    exact .inr ⟨c,text,rfl,rfl,run,slice⟩

theorem Hit.whole_string (w : Hit m s i count result) (ok : i ≤ result.stop) :
    ∃ text, getMatchString s ⟨i,result.stop⟩ = .done text ∧
      text.val = (segment m s (position m s i w.valid).val w.state.index).drop
        (i-offset m s (position m s i w.valid).val) := by
  refine ⟨StringFn.interval s i result.stop,?_,w.whole⟩
  have bounds : matchBounds s ⟨i,result.stop⟩ = true := decide_eq_true ⟨ok,w.endBound⟩
  simp only [getMatchString,bounds,↓reduceIte]
  rfl

/-- First observable writes performed by the actual result construction.
The index property keeps the requested start, even inside a pair. -/
structure Published (δ : Dispatch) (r : Realm) (h : Heap)
    (s : JSString) (i : Nat) (result : MatchResult) (tree : Grammar.Node)
    (indices : Bool) (arr : ObjectId) : Prop where
  ordered : i ≤ result.stop
  bounded : result.stop ≤ s.val.length
  writes : ∃ h₁ h₂ h₃ h₄,
    Runs δ h (arrayCreate r (result.captures.length+1)) h₁ (.ok arr) ∧
    Runs δ h₁ (createDataPropertyOrThrow arr (key "index") (.number (Number.ofInt i))) h₂ (.ok ()) ∧
    Runs δ h₂ (createDataPropertyOrThrow arr (key "input") (.string s)) h₃ (.ok ()) ∧
    Runs δ h₃ (createDataPropertyOrThrow arr (key "0")
      (.string (StringFn.interval s i result.stop))) h₄ (.ok ()) ∧
    ∃ groups names groupNames h₅ h₆,
      Runs δ h₄ (RegExpResults.makeGroups arr (tree.contains .GroupName)) h₅ (.ok groups) ∧
      RegExpResults.resultCaptureNames tree = some names ∧
      Runs δ h₅ (RegExpResults.putCaptures s arr groups result.captures names) h₆ (.ok groupNames) ∧
      (indices = true → ∃ idx h₇ h₈,
        Runs δ h₆ (makeMatchIndicesIndexPairArray r s (some ⟨i,result.stop⟩ :: result.captures)
          groupNames (tree.contains .GroupName)) h₇ (.ok idx) ∧
        Runs δ h₇ (createDataPropertyOrThrow arr (key "indices") (.object idx)) h₈ (.ok ()))

theorem published {tree : Grammar.Node} {indices : Bool}
    (run : Runs δ h (regExpResultArray r s i result tree indices) final (.ok id)) :
    Published δ r h s i result tree indices id := by
  by_cases count : result.captures.length = countLeftCapturingParensWithin tree ∧
      result.captures.length < 2^32-1
  · simp only [regExpResultArray,Bind.bind] at run
    rw [ite_eq_left count] at run
    obtain ⟨h₁,arr,a,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
    obtain ⟨h₂,_,b,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
    obtain ⟨h₃,_,c,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
    obtain ⟨mid,text,d,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
    obtain ⟨h₄,_,e,tail⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
    unfold getMatchString at d
    split at d
    · rename_i ok
      cases d
      obtain ⟨h₅,g,f,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split tail
      split at run
      · rename_i ns names
        obtain ⟨h₆,gn,put,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
        split at run
        · obtain ⟨h₇,idx,mk,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
          obtain ⟨h₈,_,emit,run⟩ := Ecma262.Runtime.Conventions.bind_ok_split run
          cases run
          exact ⟨(of_decide_eq_true ok).1,(of_decide_eq_true ok).2,h₁,h₂,h₃,h₄,a,b,c,e,
            g,ns,gn,h₅,h₆,f,names,put,fun _ => ⟨idx,h₇,final,mk,emit⟩⟩
        · cases run
          exact ⟨(of_decide_eq_true ok).1,(of_decide_eq_true ok).2,h₁,h₂,h₃,h₄,a,b,c,e,
            g,ns,gn,h₅,final,f,names,put,by intro; contradiction⟩
      · exact False.elim (EnvironmentRecords.no_required run)
    · exact False.elim (EnvironmentRecords.no_required d)
  · simp only [regExpResultArray,Bind.bind] at run
    rw [ite_eq_right count] at run
    exact False.elim (EnvironmentRecords.no_required run)

end Ecma262.Runtime.PatternAudit
