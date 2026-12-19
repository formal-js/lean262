module

public import Ecma262.Runtime.StackConstructors.Registration
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Disposal

@[expose] public section

namespace Ecma262.Runtime.StackConstructors
open ReferenceRecords CollectionKeys.Methods
open ExpressionCoverage.StaticSeries.Resources

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {o fn : ObjectId}
  {mode : Bool} {c : Cell} {s : DisposableSlots} {args : List Value} {waiter : Option AwaitOp}
  {op : DisposableMethod} {v : Value}

def body (r : Realm) (mode : Bool) (op : DisposableMethod) (o : ObjectId) (c : Cell)
    (s : DisposableSlots) (args : List Value) (waiter : Option AwaitOp) :=
  let pending := fun work : Program Value =>
    if s.disposed then Program.raise .referenceError else work
  match op with
  | .disposed => Program.done (Value.boolean s.disposed)
  | .dispose => disposeStack r mode o c s waiter
  | .adopt => pending (adoptResource r mode o (argument args 0) (argument args 1))
  | .«defer» => pending (deferResource r mode o (argument args 0))
  | .move => pending (moveStack r mode o c s)
  | .use => pending (useResource r mode o (argument args 0))

/-- Brand checks are common to both families and precede any state
inspection or user code. The asynchronous dispose algorithm body is
entered via the promise-creating action in method_call. -/
theorem inspect (found : h.objects o = some c) :
    Runs δ h (disposableMethod r mode op (.object o) args waiter) final out ↔
      match c.stackSlots mode with
      | none => final = h ∧ out = .error (.fault .typeError)
      | some slots => Runs δ h (body r mode op o c slots args waiter) final out := by
  simp only [disposableMethod,Bind.bind,requireObject,done_bind,read_at found]
  cases slot : c.stackSlots mode
  · exact finish
  · cases op <;> rfl

theorem primitive (notObject : ∀ o, v ≠ .object o) :
    disposableMethod r mode op v args waiter = .raise .typeError := by
  cases v <;> first | rfl | exact False.elim (notObject _ rfl)

theorem disposed (found : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    Runs δ h (disposableMethod r mode .disposed (.object o) args waiter) final out ↔
      final = h ∧ out = .ok (.boolean s.disposed) := by
  rw [inspect found,brand]
  exact finish

theorem blocked (found : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (closed : s.disposed = true) (other : op ≠ .disposed) :
    Runs δ h (disposableMethod r mode op (.object o) args waiter) final out ↔
      final = h ∧ out = (if op = .dispose then .ok .undefined else .error (.fault .referenceError)) := by
  rw [inspect found,brand]
  cases op <;> try contradiction
  all_goals simp only [body,disposeStack,closed,ite_true]; exact finish

def transfer (r : Realm) (mode : Bool) (h : Heap) (o next : ObjectId) (c : Cell) (s : DisposableSlots) :=
  (h.set next (movedStack r mode s.resources)).set o
    (c.withStack mode {disposed := true,movedTo := some next})

theorem move (found : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (ready : s.disposed = false) :
    Runs δ h (disposableMethod r mode .move (.object o) args waiter) final out ↔
      ∃ next, h.objects next = none ∧ final = transfer r mode h o next c s ∧
        out = .ok (.object next) := by
  rw [inspect found,brand]
  simp only [body,ready,Bool.false_eq_true,ite_false,moveStack,Bind.bind,
    Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,made,rest⟩
    obtain ⟨next,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp made
    have ne : o ≠ next := by rintro rfl; rw [found] at free; contradiction
    have present := (Heap.get_other _ next _ (movedStack r mode s.resources) ne).trans found
    dsimp only [Conventions.continueWith] at rest
    erw [write_at present] at rest
    cases rest
    exact ⟨next,free,rfl,rfl⟩
  · rintro ⟨next,free,rfl,rfl⟩
    have ne : o ≠ next := by rintro rfl; rw [found] at free; contradiction
    have present := (Heap.get_other _ next _ (movedStack r mode s.resources) ne).trans found
    exact ⟨_,_,.step (.alloc free) .done,.step (.write present) .done⟩

theorem transfer_shape (r : Realm) (mode : Bool) (s : DisposableSlots)
    (different : fn ≠ o) (c : Cell) :
    let dst := movedStack r mode s.resources
    let src := c.withStack mode {disposed := true,movedTo := some fn}
    let after := transfer r mode h o fn c s
    after.objects o = some src ∧ after.objects fn = some dst ∧
    src.stackSlots mode = some {disposed := true,movedTo := some fn} ∧
    dst.stackSlots mode = some {resources := s.resources} ∧
    Instances.FreshOrdinary dst (r.disposableProto mode) := by
  refine ⟨Heap.get_set ..,(Heap.get_other _ _ _ _ different).trans (Heap.get_set ..),?_⟩
  cases mode <;> exact ⟨rfl,rfl,⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩⟩

def mark (h : Heap) (mode : Bool) (o : ObjectId) (c : Cell) (s : DisposableSlots) :=
  h.set o (c.withStack mode {s with disposed := true})

def deliver : Completion → Program Value
  | .normal (some v) => .done v
  | .throw e => .fail (.thrown e)
  | _ => required none

/-- Marking the stack disposed precedes all callbacks. The walk uses the
snapshot in reverse registration order, including the continuation after
each failed callback. It combines successive errors with SuppressedError. -/
theorem dispose (found : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (ready : s.disposed = false) :
    Runs δ h (disposableMethod r mode .dispose (.object o) args waiter) final out ↔
      followed (Disposal.walk δ r waiter s.resources.reverse false false (.normal (some .undefined)))
        (fun result => run δ (deliver result)) (mark h mode o c s) final out := by
  rw [inspect found,brand]
  simp only [body,disposeStack,ready,Bool.false_eq_true,ite_false,Bind.bind,write_at found]
  rw [←Disposal.dispose,←run_bind]
  rfl

theorem marked (r : Realm) (mode : Bool) (h : Heap) (o : ObjectId) (c : Cell)
    (s : DisposableSlots) :
    let after := mark h mode o c s
    Runs δ after (disposableMethod r mode .disposed (.object o) []) after (.ok (.boolean true)) ∧
    Runs δ after (disposableMethod r mode .dispose (.object o) [] waiter) after (.ok .undefined) := by
  intro after
  have live : after.objects o = some (c.withStack mode {s with disposed := true}) := Heap.get_set ..
  have brand : (c.withStack mode {s with disposed := true}).stackSlots mode =
      some {s with disposed := true} := by cases mode <;> rfl
  exact ⟨(disposed live brand).mpr ⟨rfl,rfl⟩,
    (blocked live brand rfl (by decide : DisposableMethod.dispose ≠ .disposed)).mpr ⟨rfl,rfl⟩⟩

end Ecma262.Runtime.StackConstructors
