module

public import Ecma262.Runtime.ZipAudit.Yield

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open Zip

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {δ : Dispatch} {h final : Heap} {out : Outcome Row}

/-- The probe in IteratorZip uses IteratorStep. Unlike IteratorStepValue,
it tests only the done getter of the next result. In particular there
is no Get(value) between a false done and a strict length mismatch. -/
def probe (r : Realm) (it : IteratorRecord) : Program (Outcome Bool) := do
  match ← (call it.nextMethod (.object it.iterator) []).capture with
  | .error e => return .error e
  | .ok (.object obj) => (iteratorComplete r obj).capture
  | .ok _ => return .error (.fault .typeError)

theorem strict_cons (r : Realm) (it : IteratorRecord) (its : List IteratorRecord) :
    strictTail r (it :: its) = Program.bind (probe r it) fun
      | .error e => iteratorCloseAll r its (.error e)
      | .ok true => strictTail r its
      | .ok false => mismatch r (it :: its) := by
  rw [strictTail]
  simp only [probe,IteratorRecord.step,IteratorRecord.next,Option.toList_none,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  congr 1
  funext answer
  cases answer with
  | error => rfl
  | ok v =>
    cases v <;> try rfl
    change Program.bind (Program.bind (iteratorComplete r _).capture _) _ = _
    rw [Program.bind_assoc]
    congr 1
    funext done
    rcases done with e|(_|_) <;> rfl

def typeError (r : Realm) := errorCell (r.errorProto (.native .typeError))

/-- The new TypeError is allocated before entering even the first
return getter. Closing cannot replace that thrown object. -/
theorem mismatch_iff (its : List IteratorRecord) :
    Runs δ h (mismatch r its) final out ↔
      ∃ o replies, h.objects o = none ∧
        Closures δ r (h.set o (typeError r)) its.reverse replies final ∧
        out = .error (.thrown (.object o)) := by
  change Runs δ h (Program.bind (Program.bind (alloc (typeError r)) (fun o => Program.done (.object o)))
    fun v => iteratorCloseAll r its (.error (.thrown v))) final out ↔ _
  rw [Program.bind_assoc]
  change Runs δ h (Program.bind (alloc (typeError r)) fun o =>
    iteratorCloseAll r its (.error (.thrown (.object o)))) final out ↔ _
  have alloc_iff {mid : Heap} {ans : Outcome ObjectId} :
      Runs δ h (alloc (typeError r)) mid ans ↔
        ∃ o, h.objects o = none ∧ mid = h.set o (typeError r) ∧ ans = .ok o := by
    change ReferenceRecords.run δ _ h mid ans ↔ _
    rw [ReferenceRecords.run_alloc]; rfl
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨mid,o,run,tail⟩|⟨e,run,_⟩)
    · obtain ⟨o,fresh,rfl,eq⟩ := alloc_iff.mp run
      cases eq
      obtain ⟨⟨answers,closed⟩,eq⟩ :=
        (throw_iff (.object _) its).mp tail
      exact ⟨_,answers,fresh,closed,eq⟩
    · obtain ⟨_,_,_,eq⟩ := alloc_iff.mp run; contradiction
  · rintro ⟨o,replies,free,closed,eq⟩
    refine .inl ⟨_,o,alloc_iff.mpr ⟨o,free,rfl,rfl⟩,?_⟩
    exact (throw_iff (.object o) its).mpr ⟨⟨replies,closed⟩,eq⟩

private theorem probe_normal (it : IteratorRecord) (e : Abrupt) :
    ¬ Runs δ h (probe r it) final (.error e) := by
  intro run
  obtain ⟨_,reply,_,tail⟩ := inspect_iff.mp run
  rcases reply with err|v
  · cases tail
  · cases v with
    | object obj =>
      obtain ⟨_,bad,_⟩ := ArgumentAudit.captured (p := iteratorComplete r obj) tail
      contradiction
    | _ => cases tail

/-- Exact execution after the first iterator reports done. A probe
that throws is removed before cleanup. A probe returning an open
result is still among the recipients of return. -/
inductive Strict (δ : Dispatch) (r : Realm) :
    Heap → List IteratorRecord → Heap → Outcome Row → Prop where
  | done {h : Heap} : Strict δ r h [] h (.ok none)
  | ended {h final : Heap} {out : Outcome Row} (probeDone : Runs δ h (probe r it) mid (.ok (.ok true)))
      (tail : Strict δ r mid its final out) : Strict δ r h (it :: its) final out
  | failed {h final : Heap} (probeError : Runs δ h (probe r it) mid (.ok (.error e)))
      (cleanup : Cleanup δ r mid (.error e) its.reverse answers final result) :
      Strict δ r h (it :: its) final result
  | longer {h final : Heap} (probeOpen : Runs δ h (probe r it) mid (.ok (.ok false)))
      (fresh : mid.objects o = none)
      (cleanup : Closures δ r (mid.set o (typeError r)) (it :: its).reverse answers final) :
      Strict δ r h (it :: its) final (.error (.thrown (.object o)))

theorem strict_iff (its : List IteratorRecord) :
    Runs δ h (strictTail r its) final out ↔ Strict δ r h its final out := by
  induction its generalizing h with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro spec; cases spec; exact .done
  | cons it its ih =>
    rw [strict_cons,Conventions.bang_iff (fun _ => probe_normal _)]
    constructor
    · rintro ⟨mid,e|(_|_),first,more⟩
      · obtain ⟨answers,close⟩ := (close_iff its _).mp more
        exact .failed first close
      · obtain ⟨o,answers,fresh,close,eq⟩ := (mismatch_iff _).mp more
        subst out; exact .longer first fresh close
      · exact .ended first (ih.mp more)
    · intro spec
      cases spec with
      | ended done tail => exact ⟨_,_,done,ih.mpr tail⟩
      | failed run cleanup => exact ⟨_,_,run,(close_iff its _).mpr ⟨_,cleanup⟩⟩
      | longer run fresh cleanup => exact ⟨_,_,run,(mismatch_iff _).mpr ⟨_,_,fresh,cleanup,rfl⟩⟩

end Ecma262.Runtime.ZipAudit
