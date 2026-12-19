module

public import Ecma262.Runtime.StackConstructors.History.Prefix

@[expose] public section

namespace Ecma262.Runtime.StackConstructors.History

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def slots (mode : Bool) (o : ObjectId) (h : Heap) :=
  (h.objects o).bind (fun c => c.stackSlots mode)

def state (mode : Bool) (o : ObjectId) (h : Heap) :=
  (slots mode o h).map DisposableSlots.disposed

/-- Segments between the selected stack's operations can include
arbitrary program execution, suspension or administrative transitions
that keep the entire object store intact. -/
inductive Segment (δ : Dispatch) : Heap → Heap → Prop
  | execution {p : Program α} (run : Runs δ h p final out) : Segment δ h final
  | suspension {p : Program α} (pause : Suspends δ h p final point next) : Segment δ h final
  | async (started : AsyncRun δ h ctx cap task final) : Segment δ h final
  | frames (same : h.objects = final.objects) : Segment δ h final

/-- Projection onto one stack identity, beginning after construction
or transfer. The list records invocations of the two closing intrinsic
algorithms. Appends can refer to an older owner of the resource list.
A segment that changes the selected stack's slots must be decomposed,
including reentrant operations inside a getter or disposer. -/
inductive Trace (δ : Dispatch) (mode : Bool) (o : ObjectId) :
    Heap → Heap → List DisposableMethod → Prop
  | nil : Trace δ mode o h h []
  | ambient (action : Segment δ h final) (frame : slots mode o final = slots mode o h) :
      Trace δ mode o h final []
  | append (run : Runs δ h (appendStackResource owner mode resource) final out) :
      Trace δ mode o h final []
  | move (run : Runs δ h (disposableMethod r mode .move (.object o) args waiter) final out) :
      Trace δ mode o h final [.move]
  | dispose (run : Runs δ h (beginDispose mode o) final out) :
      Trace δ mode o h final [.dispose]
  | thenDo (one : Trace δ mode o h mid a) (two : Trace δ mode o mid final b) :
      Trace δ mode o h final (a ++ b)

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o owner : ObjectId}
  {mode b : Bool} {c : Cell} {s : DisposableSlots} {args : List Value} {waiter : Option AwaitOp}
  {events : List DisposableMethod} {resource : DisposableResource}

theorem observe (found : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    state mode o h = some s.disposed := by simp [state,slots,found,brand]

theorem branded (initial : state mode o h = some b) :
    ∃ c s, h.objects o = some c ∧ c.stackSlots mode = some s ∧ s.disposed = b := by
  simpa [state,slots,Option.map_eq_some_iff,Option.bind_eq_some_iff,exists_and_left,
    and_assoc,exists_comm] using initial

theorem created (run : Runs δ h (disposableConstructor r mode (some target)) final (.ok o)) :
    state mode o final = some false := by
  rcases constructor_iff.mp run with ⟨_,p,_,_,_,rfl,eq⟩|⟨_,_,bad⟩
  · cases eq
    exact observe (Heap.get_set ..) (shape p mode).2.2.2.1
  · contradiction

theorem moved_in {src : ObjectId} (found : h.objects src = some c)
    (brand : c.stackSlots mode = some s)
    (run : Runs δ h (disposableMethod r mode .move (.object src) args waiter)
      final (.ok (.object o))) :
    h.objects o = none ∧ state mode o final = some false := by
  cases prior : s.disposed with
  | true =>
    have result := (blocked found brand prior (by decide : DisposableMethod.move ≠ .disposed)).mp run
    cases result.2
  | false =>
    obtain ⟨dst,free,rfl,eq⟩ := (move found brand prior).mp run
    cases eq
    have apart : o ≠ src := by rintro rfl; rw [free] at found; contradiction
    obtain ⟨_,live,_,slots,_⟩ := transfer_shape (h := h) r mode s apart c
    exact ⟨free,observe live slots⟩

theorem append_preserves (run : Runs δ h (appendStackResource owner mode resource) final out) :
    state mode o final = state mode o h := by
  have chain : Append mode resource owner h final out := by
    rw [←run_append (δ := δ)]
    exact run
  clear run
  induction chain with
  | @here s start dst cell live brand owner =>
    by_cases same : o = dst
    · subst dst
      rw [observe live brand]
      exact observe (s := {s with resources := s.resources ++ [resource]})
        (Heap.get_set ..) (by cases mode <;> rfl)
    · simp only [state,slots,push,Heap.get_other _ _ _ _ same]
  | moved _ _ _ _ ih => exact ih

theorem after_move (initial : state mode o h = some b)
    (run : Runs δ h (disposableMethod r mode .move (.object o) args waiter) final out) :
    state mode o final = some true := by
  obtain ⟨c,s,found,brand,rfl⟩ := branded initial
  cases prior : s.disposed with
  | false =>
    obtain ⟨_,_,rfl,_⟩ := (move found brand prior).mp run
    exact observe (s := {disposed := true, movedTo := some _}) (Heap.get_set ..)
      (by cases mode <;> rfl)
  | true =>
    rw [(blocked found brand prior (by decide : DisposableMethod.move ≠ .disposed) |>.mp run).1,
      initial,prior]

theorem after_begin (initial : state mode o h = some b)
    (run : Runs δ h (beginDispose mode o) final out) : state mode o final = some true := by
  obtain ⟨c,s,found,brand,rfl⟩ := branded initial
  rw [begin_iff found brand] at run
  split at run
  · rw [run.1,initial,show s.disposed = true from by assumption]
  · rw [run.1]
    exact observe (s := {s with disposed := true}) (Heap.get_set ..)
      (by cases mode <;> rfl)

def closes (events : List DisposableMethod) := events.any fun op =>
  decide (op = .move ∨ op = .dispose)

theorem Trace.state_after (trace : Trace δ mode o h final events)
    (initial : state mode o h = some b) :
    state mode o final = some (b || closes events) := by
  induction trace generalizing b with
  | nil => simpa [closes] using initial
  | ambient _ frame => simpa [state,frame,closes] using initial
  | append run => rw [append_preserves run]; simpa [closes] using initial
  | move run => rw [after_move initial run]; cases b <;> rfl
  | dispose run => rw [after_begin initial run]; cases b <;> rfl
  | thenDo _ _ one two =>
    rw [two (one initial)]
    simp [closes,Bool.or_assoc]

theorem Trace.pending (trace : Trace δ mode o h final events)
    (initial : state mode o h = some false) :
    state mode o final = some false ↔ .move ∉ events ∧ .dispose ∉ events := by
  rw [trace.state_after initial]
  simp [closes,List.any_eq_false]
  grind

theorem Trace.irreversible (trace : Trace δ mode o h final events)
    (initial : state mode o h = some true) : state mode o final = some true := by
  rw [trace.state_after initial]; rfl

theorem Trace.getter (trace : Trace δ mode o h final events)
    (initial : state mode o h = some false) :
    Runs δ final (disposableMethod r mode .disposed (.object o) []) final
      (.ok (.boolean (closes events))) := by
  obtain ⟨_,_,found,brand,eq⟩ := branded (trace.state_after initial)
  rw [disposed found brand,eq]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.StackConstructors.History
