module

public import Ecma262.Runtime.IteratorHelper
public import Ecma262.Runtime.ArgumentAudit.Completion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {r : Realm} {δ : Dispatch} {h final : Heap} {out : Outcome α}

theorem inspect_iff {p : Program α} {k : Outcome α → Program β} {result : Outcome β} :
    Runs δ h (Program.bind p.capture k) final result ↔
      ∃ mid answer, Runs δ h p mid answer ∧ Runs δ mid (k answer) final result := by
  change run δ _ h final result ↔ _
  rw [ArgumentAudit.run_inspect]
  rfl

theorem normal_iff {p : Program α} {k : α → Program β} {v : β} :
    Runs δ h (Program.bind p k) final (.ok v) ↔
      ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) final (.ok v) := by
  rw [Conventions.question_iff]; simp

theorem bind_done (p : Program α) : Program.bind p Program.done = p := Program.bind_done p

/-- Actions before the completion-priority rules of IteratorClose.
Both looking up return and invoking it can independently throw. -/
def closing (r : Realm) (i : IteratorRecord) : Program (Option Value) := do
  let receiver := Value.object i.iterator
  let some method ← getMethod r receiver (key "return") | return none
  return some (← call (.object method) receiver)

abbrev Reply := Outcome (Option Value)

/-- One entry per record, including absent return methods. The list is
in execution order, which is the reverse of the open iterator list. -/
inductive Closures (δ : Dispatch) (r : Realm) :
    Heap → List IteratorRecord → List Reply → Heap → Prop where
  | nil {h : Heap} : Closures δ r h [] [] h
  | cons {h final : Heap} (head : Runs δ h (closing r it) mid answer)
      (tail : Closures δ r mid its replies final) :
      Closures δ r h (it :: its) (answer :: replies) final

private theorem single (i : IteratorRecord) (p : Outcome α) :
    Runs δ h (i.close r p) final out ↔
    ∃ answer, Runs δ h (closing r i) final answer ∧ out = IteratorRecord.closeDecision p answer := by
  change Runs δ h (Program.bind (closing r i).capture fun answer =>
    Program.endWith (IteratorRecord.closeDecision p answer)) final out ↔ _
  rw [inspect_iff]
  simp only [EnvironmentRecords.finish_iff]
  constructor
  · rintro ⟨mid,ans,run,rfl,rfl⟩; exact ⟨_,run,rfl⟩
  · rintro ⟨ans,run,rfl⟩; exact ⟨_,_,run,rfl,rfl⟩

/-- Allocation is the only permitted change before the next close.
A thrown language value already has its identity. -/
def Prepared (r : Realm) (h : Heap) (p : Outcome α) (mid : Heap) (q : Outcome α) : Prop :=
  match p with
  | .error (.fault err) =>
    ∃ o, h.objects o = none ∧ mid = h.set o (errorCell (r.errorProto (.native err))) ∧
      q = .error (.thrown (.object o))
  | p => mid = h ∧ q = p

private theorem prepare_iff (p : Outcome α) (k : Outcome α → Program α) :
    Runs δ h (withIteratorCompletion r p k) final out ↔
      ∃ mid q, Prepared r h p mid q ∧ Runs δ mid (k q) final out := by
  rcases p with (_|kind|_)|x
  all_goals first | (simp [withIteratorCompletion,Prepared,and_assoc]; done) | skip
  let cell := errorCell (r.errorProto (.native kind))
  have newObj {mid : Heap} {ans : Outcome ObjectId} :
      Runs δ h (alloc cell) mid ans ↔
        ∃ o, h.objects o = none ∧ mid = h.set o cell ∧ ans = .ok o := by
    change ReferenceRecords.run δ _ h mid ans ↔ _
    rw [ReferenceRecords.run_alloc]; rfl
  change Runs δ h (Program.bind (alloc cell) fun o => k (.error (.thrown (.object o)))) final out ↔ _
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨mid,o,run,tail⟩|⟨e,run,_⟩)
    · obtain ⟨obj,free,rfl,eq⟩ := newObj.mp run
      cases eq
      exact ⟨_,_,⟨_,free,rfl,rfl⟩,tail⟩
    · obtain ⟨_,_,_,eq⟩ := newObj.mp run; contradiction
  · rintro ⟨_,_,⟨o,free,rfl,rfl⟩,tail⟩
    exact .inl ⟨_,o,newObj.mpr ⟨o,free,rfl,rfl⟩,tail⟩

/-- The reply at each position comes from the getter and call in the
heap after preparing that position's incoming completion. -/
inductive Cleanup (δ : Dispatch) (r : Realm) :
    Heap → Outcome α → List IteratorRecord → List Reply → Heap → Outcome α → Prop where
  | nil {h : Heap} {out : Outcome α} (last : Prepared r h p f out) : Cleanup δ r h p [] [] f out
  | cons {h before : Heap} {out : Outcome α} (start : Prepared r h p before q) (head : Runs δ before (closing r it) mid answer)
      (tail : Cleanup δ r mid (IteratorRecord.closeDecision q answer) its replies f out) :
      Cleanup δ r h p (it :: its) (answer :: replies) f out

private theorem trace (its : List IteratorRecord) (p : Outcome α) :
    Runs δ h (closeInOrder r its p) final out ↔
      ∃ replies, Cleanup δ r h p its replies final out := by
  induction its generalizing h p with
  | nil =>
    rw [closeInOrder,prepare_iff]
    constructor
    · rintro ⟨_,_,prep,endRun⟩
      cases endRun; exact ⟨[],.nil prep⟩
    · rintro ⟨_,steps⟩; cases steps with
      | nil prep => exact ⟨_,_,prep,.done⟩
  | cons i its ih =>
    rw [closeInOrder,prepare_iff]
    constructor
    · rintro ⟨before,q,start,more⟩
      obtain ⟨mid,answer,head,tail⟩ := inspect_iff.mp more
      obtain ⟨a,step,rfl⟩ := (single i q).mp head
      obtain ⟨rest,steps⟩ := (ih _).mp tail
      exact ⟨a::rest,.cons start step steps⟩
    · rintro ⟨_,steps⟩
      cases steps with
      | cons start head tail =>
        exact ⟨_,_,start,inspect_iff.mpr ⟨_,_,(single _ _).mpr ⟨_,head,rfl⟩,(ih _).mpr ⟨_,tail⟩⟩⟩

theorem close_iff (its : List IteratorRecord) (p : Outcome α) :
    Runs δ h (iteratorCloseAll r its p) final out ↔
      ∃ replies, Cleanup δ r h p its.reverse replies final out :=
  trace its.reverse p
theorem Closures.length {its : List IteratorRecord} {replies : List Reply}
    (q : Closures δ r h its replies final) : replies.length = its.length := by
  induction q <;> simp [*]

def Throw : Abrupt → Prop
  | .fault _ | .thrown _ => True
  | .returned _ => False

theorem protected_throw {e : Abrupt} (err : Throw e) (replies : List Reply) :
    replies.foldl IteratorRecord.closeDecision (.error e : Outcome α) = .error e := by
  induction replies with
  | nil => rfl
  | cons _ _ ih => cases e <;> first | exact ih | contradiction

theorem Cleanup.length {its : List IteratorRecord} {replies : List Reply} {p : Outcome α}
    (q : Cleanup δ r h p its replies final out) : replies.length = its.length := by
  induction q <;> simp [*]

theorem thrown_trace {v : Value} {its : List IteratorRecord} {replies : List Reply} :
    Cleanup δ r h (.error (.thrown v)) its replies final out ↔
      Closures δ r h its replies final ∧ out = .error (.thrown v) := by
  induction its generalizing h replies with
  | nil =>
    constructor
    · intro q; cases q with
      | nil prep => obtain ⟨rfl,rfl⟩ := prep; exact ⟨.nil,rfl⟩
    · rintro ⟨q,rfl⟩; cases q; exact .nil ⟨rfl,rfl⟩
  | cons i its ih =>
    constructor
    · intro q; cases q with
      | cons prep head tail =>
        obtain ⟨rfl,rfl⟩ := prep
        obtain ⟨closed,eq⟩ := ih.mp tail
        exact ⟨.cons head closed,eq⟩
    · rintro ⟨q,eq⟩
      cases q with
      | cons head tail =>
        exact .cons (q := .error (.thrown v)) ⟨rfl,rfl⟩ head (ih.mpr ⟨tail,eq⟩)

theorem throw_iff (v : Value) (its : List IteratorRecord) :
    Runs δ h (iteratorCloseAll r its (.error (.thrown v))) final out ↔
      (∃ replies, Closures δ r h its.reverse replies final) ∧ out = .error (.thrown v) := by
  simp only [close_iff,thrown_trace,exists_and_right]

theorem guard_iff (its : List IteratorRecord) (work : Program α) :
    Runs δ h (ifAbruptCloseIterators r its work) final out ↔
    (∃ x, Runs δ h work final (.ok x) ∧ out = .ok x) ∨
      ∃ mid e replies, Runs δ h work mid (.error e) ∧ Cleanup δ r mid (.error e) its.reverse replies final out := by
  unfold ifAbruptCloseIterators
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,inspect_iff]
  constructor
  · rintro ⟨mid,x,run,last⟩
    cases x with
    | ok v => cases last; exact .inl ⟨_,run,rfl⟩
    | error e =>
      obtain ⟨replies,steps⟩ := (close_iff its _).mp last
      exact .inr ⟨_,e,replies,run,steps⟩
  · rintro (⟨x,run,rfl⟩ | ⟨mid,e,replies,run,steps⟩)
    · exact ⟨_,_,run,.done⟩
    · exact ⟨_,_,run,(close_iff its _).mpr ⟨_,steps⟩⟩

/-- Even if closing any of the remaining iterators fails, a pending
internal error is allocated exactly once by this cleanup operation. -/
theorem fault_trace {err : Fault} {its : List IteratorRecord} {replies : List Reply} :
    Cleanup δ r h (.error (.fault err)) its replies final out ↔
      ∃ o, h.objects o = none ∧
        Closures δ r (h.set o (errorCell (r.errorProto (.native err)))) its replies final ∧
        out = .error (.thrown (.object o)) := by
  constructor
  · intro trace
    cases trace with
    | nil prep =>
      obtain ⟨o,free,rfl,rfl⟩ := prep
      exact ⟨_,free,.nil,rfl⟩
    | cons prep head tail =>
      obtain ⟨o,free,rfl,rfl⟩ := prep
      obtain ⟨closed,eq⟩ := (thrown_trace (v := .object o)).mp tail
      exact ⟨_,free,.cons head closed,eq⟩
  · rintro ⟨o,free,steps,rfl⟩
    cases steps with
    | nil => exact .nil ⟨o,free,rfl,rfl⟩
    | cons head tail =>
      exact .cons (q := .error (.thrown (.object o))) ⟨o,free,rfl,rfl⟩ head
        ((thrown_trace (v := .object o)).mpr ⟨tail,rfl⟩)

/-- If the priority rules select a fault, the trace splits at the
allocation. All closes after the split see the same pending object.
The heap at that split includes every preceding getter and call. -/
def Allocation (δ : Dispatch) (r : Realm) (h : Heap) (p : Outcome α)
    (its : List IteratorRecord) (replies : List Reply) (final : Heap)
    (out : Outcome α) (err : Fault) : Prop :=
  ∃ prior later left right mid obj,
    its = prior ++ later ∧ replies = left ++ right ∧
    Closures δ r h prior left mid ∧ left.foldl IteratorRecord.closeDecision p = .error (.fault err) ∧
    mid.objects obj = none ∧
    Closures δ r (mid.set obj (errorCell (r.errorProto (.native err)))) later right final ∧
    out = .error (.thrown (.object obj))

def Realized (δ : Dispatch) (r : Realm) (h : Heap) (p : Outcome α)
    (its : List IteratorRecord) (replies : List Reply) (final : Heap)
    (out wanted : Outcome α) : Prop :=
  match wanted with
  | .error (.fault err) => Allocation δ r h p its replies final out err
  | q => Closures δ r h its replies final ∧ out = q

theorem Cleanup.realized {p : Outcome α} {its : List IteratorRecord} {replies : List Reply}
    (run : Cleanup δ r h p its replies final out) :
    Realized δ r h p its replies final out (replies.foldl IteratorRecord.closeDecision p) := by
  induction its generalizing h p replies with
  | nil =>
    cases run with
    | nil prep =>
      rcases p with (_|err|_)|x
      case error.fault =>
        obtain ⟨obj,free,rfl,rfl⟩ := prep
        exact ⟨[],[],[],[],h,obj,rfl,rfl,.nil,rfl,free,.nil,rfl⟩
      all_goals obtain ⟨rfl,rfl⟩ := prep; exact ⟨.nil,rfl⟩
  | cons it its ih =>
    by_cases fault : ∃ err, p = .error (.fault err)
    · obtain ⟨err,rfl⟩ := fault
      obtain ⟨obj,free,steps,eq⟩ := fault_trace.mp run
      rw [protected_throw (e := .fault err) (by trivial)]
      exact ⟨[],_,[],_,_,obj,rfl,rfl,.nil,rfl,free,steps,eq⟩
    cases run with
    | cons prep head tail =>
      rename_i q mid₁ a rest start
      have clean : start = h ∧ q = p := by
        rcases p with (_|err|_)|x
        case error.fault => exact False.elim (fault ⟨err,rfl⟩)
        all_goals exact prep
      obtain ⟨rfl,rfl⟩ := clean
      have next := ih tail
      rw [List.foldl_cons]
      unfold Realized at next ⊢
      split at next
      · rename_i err eq
        obtain ⟨is,js,ls,rs,mid,obj,rfl,rfl,steps,whereAt,free,closed,answer⟩ := next
        exact ⟨it::is,js,a::ls,rs,mid,obj,rfl,rfl,.cons head steps,whereAt,free,closed,answer⟩
      · exact ⟨.cons head next.1,next.2⟩

end Ecma262.Runtime.ZipAudit
