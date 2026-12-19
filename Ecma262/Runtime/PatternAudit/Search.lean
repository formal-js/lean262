module

public import Ecma262.Runtime.PatternAudit.Results

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PatternAudit
open RegExp ReferenceRecords RegExpReplaceAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {obj arr : ObjectId}
  {s : JSString} {slots : Slots} {i j : Nat} {result : MatchResult}

/-- All skipped attempts were real failures of the same compiled pattern,
with no lastIndex writes and no restart after a sticky failure. -/
inductive Attempts (slots : Slots) (s : JSString) (j : Nat) (result : MatchResult) : Nat → Prop
  | found (ok : RegExp.matchAt slots s j = some (some result)) : Attempts slots s j result j
  | miss {i : Nat} (failed : RegExp.matchAt slots s i = some none) (valid : i ≤ s.val.length)
      (unstuck : slots.flags.val.contains 121 = false)
      (more : Attempts slots s j result
        (advanceStringIndex s i (hasEitherUnicodeFlag (modeOf slots.flags)))) :
      Attempts slots s j result i

theorem Attempts.last (tried : Attempts slots s j result i) :
    RegExp.matchAt slots s j = some (some result) := by
  induction tried with
  | found eq => exact eq
  | miss _ _ _ _ ih => exact ih

theorem Attempts.first (tried : Attempts slots s j result i)
    {out : MatchResult} (eq : RegExp.matchAt slots s i = some (some out)) :
    i = j ∧ result = out := by
  cases tried with
  | found e => rw [eq] at e; cases e; exact ⟨rfl,rfl⟩
  | miss failed => rw [eq] at failed; cases failed

def Update (δ : Dispatch) (obj : ObjectId) (slots : Slots) (stop : Nat) : Effect Unit :=
  if needsIndex slots then writeIndex δ obj (Number.ofInt stop) else success ()

def Done (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) (slots : Slots)
    (i : Nat) (h final : Heap) (arr : ObjectId) : Prop :=
  ∃ j result mid, Attempts slots s j result i ∧
    Update δ obj slots result.stop h mid (.ok ()) ∧
    Runs δ mid (regExpResultArray r s (slots.start s j) result slots.pattern
      (slots.flags.val.contains 100)) final (.ok arr)

private theorem stopped {v : Nat ⊕ Option ObjectId}
    (step : search δ r obj s slots i h final (.ok v)) :
    (∃ arr, v = .inr (some arr) ∧ Done δ r obj s slots i h final arr) ∨ v = .inr none ∨
    (i ≤ s.val.length ∧ RegExp.matchAt slots s i = some none ∧
      slots.flags.val.contains 121 = false ∧ final = h ∧
      v = .inl (advanceStringIndex s i (hasEitherUnicodeFlag (modeOf slots.flags)))) := by
  unfold search at step
  split at step
  · obtain ⟨_,_,_,_,e⟩ := followed_ok.mp step
    cases e
    exact .inr (.inl rfl)
  · rename_i le
    obtain ⟨_,seen,⟨ans,matched,rfl,e⟩,tail⟩ := followed_ok.mp step
    cases e
    cases seen with
    | none =>
      by_cases sticky : slots.flags.val.contains 121 = true
      · simp only [sticky,↓reduceIte] at tail
        obtain ⟨_,_,_,_,e⟩ := followed_ok.mp tail
        cases e
        exact .inr (.inl rfl)
      · simp only [sticky] at tail
        exact .inr (.inr ⟨by omega,matched,by simpa using sticky,tail.1,Except.ok.inj tail.2⟩)
    | some result =>
      obtain ⟨mid,_,write,rest⟩ := followed_ok.mp tail
      obtain ⟨_,id,execute,rfl,eq⟩ := followed_ok.mp rest
      cases eq
      exact .inl ⟨id,rfl,i,result,mid,.found matched,write,execute⟩

private theorem loop {out : Outcome (Option ObjectId)}
    (step : Loop (search δ r obj s slots) i h final out) (ok : out = .ok (some arr)) :
    Done δ r obj s slots i h final arr := by
  induction step with
  | stop last =>
    cases ok
    obtain (⟨_,e,done⟩|e|⟨_,_,_,_,e⟩) := stopped last <;> cases e
    exact done
  | fail => cases ok
  | next first _ ih =>
    obtain (⟨_,e,_⟩|e|⟨valid,miss,sticky,rfl,e⟩) := stopped first <;> cases e
    obtain ⟨j,result,mid,tried,write,execute⟩ := ih ok
    exact ⟨j,result,mid,.miss miss valid sticky tried,write,execute⟩

theorem Done.loop (done : Done δ r obj s slots i h final arr) :
    Loop (search δ r obj s slots) i h final (.ok (some arr)) := by
  obtain ⟨j,result,mid,tried,write,execute⟩ := done
  induction tried with
  | found matched =>
    obtain ⟨w⟩ := hit matched
    apply Loop.stop
    rw [search, ite_eq_right (Nat.not_lt.mpr w.valid)]
    exact followed_ok.mpr ⟨h,some result,⟨_,matched,rfl,rfl⟩,
      followed_ok.mpr ⟨mid,(),write,followed_ok.mpr ⟨final,arr,execute,rfl,rfl⟩⟩⟩
  | miss failed valid unstuck _ ih =>
    refine Loop.next ?_ ih
    rw [search, ite_eq_right (Nat.not_lt.mpr valid)]
    refine followed_ok.mpr ⟨h,none,⟨none,failed,rfl,rfl⟩,?_⟩
    simp only [unstuck,Bool.false_eq_true,↓reduceIte]
    exact ⟨rfl,rfl⟩

theorem builtin_iff :
    Runs δ h (regExpBuiltinExec r obj s) final (.ok (some arr)) ↔
    ∃ index mid c slots,
      readLength δ r obj (key "lastIndex") h mid (.ok index) ∧
      mid.objects obj = some c ∧ c.regExp = some slots ∧
      Done δ r obj s slots (if needsIndex slots then index else 0) mid final arr := by
  change run _ _ _ _ _ ↔ _
  rw [run_intrinsic,intrinsic,followed_ok]
  constructor
  · rintro ⟨mid,index,read,rest⟩
    obtain ⟨tmp,c,⟨v,found,reverse,e⟩,slots,live,steps⟩ := followed_ok.mp rest
    subst tmp
    cases e
    exact ⟨index,mid,c,slots,read,found,live,loop steps rfl⟩
  · rintro ⟨index,mid,c,slots,read,found,live,done⟩
    exact ⟨mid,index,read,followed_ok.mpr ⟨mid,c,⟨_,found,rfl,rfl⟩,slots,live,done.loop⟩⟩

end Ecma262.Runtime.PatternAudit
