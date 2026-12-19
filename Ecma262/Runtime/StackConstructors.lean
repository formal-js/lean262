module

public import Ecma262.Runtime.StackConstructors.Inherited
public import Ecma262.Runtime.StackConstructors.Async
public import Ecma262.Runtime.StackConstructors.Suppression

@[expose] public section

namespace Ecma262.Runtime.StackConstructors
open StandardObjects
open WeakConstructors (enter wrap Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {mode : Bool} {δ : Dispatch}
  {o fn closure : ObjectId} {c f : Cell} {s : DisposableSlots} {v : Value}

theorem deferred (live : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (pending : s.disposed = false) (owner : s.movedTo = none)
    (found : h.objects fn = some f) (callable : f.callable = true) :
    Runs δ h (disposableMethod r mode .«defer» (.object o) [.object fn])
      (push h mode o c s (callback mode fn)) (.ok .undefined) := by
  rw [inspect live,brand]
  simp only [body,pending,Bool.false_eq_true,ite_false]
  apply (run_defer found).mpr
  rw [ite_eq_left callable]
  exact .inl ⟨_,(),.here live brand owner,rfl,rfl⟩

theorem Record.first_defer (installed : Record r h mode) (fresh : h.objects o = none)
    (found : h.objects fn = some f) (callable : f.callable = true) :
    let p := r.disposableProto mode
    let after := create h o p mode
    let δ := ecmaDispatch initial opts host policy
    Runs δ h (construct (r.disposableConstructor mode)) after (.ok o) ∧
      ∃ method, Runs δ after (get o (key "defer")) after (.ok (.object method)) ∧
        Runs δ after (call (.object method) (.object o) [.object fn])
          (push after mode o (cell p mode) {} (callback mode fn)) (.ok .undefined) := by
  intro p after δ
  have live : after.objects o = some (cell p mode) := Heap.get_set ..
  have ne : fn ≠ o := by rintro rfl; rw [found] at fresh; contradiction
  obtain ⟨method,desc,entry⟩ := installed.methods .«defer»
  obtain ⟨plain,typed,_,brand,_⟩ := shape p mode
  refine ⟨installed.new fresh [],method,installed.inherited live plain typed
    (unchanged (installed.proto_ne fresh)) desc .done,?_⟩
  let start := enter after r method
  apply invoked (entry.after (final := after) (unchanged (entry.fresh_ne fresh)))
    (final := push start mode o (cell p mode) {} (callback mode fn))
    (recv := .object o) (args := [.object fn])
  simp [action]
  have kept : after.objects fn = some f := (unchanged ne).trans found
  exact deferred (h := start) live brand rfl rfl kept callable

def capture (h : Heap) (r : Realm) (closure fn : ObjectId) (v : Value) :=
  initialized h r closure (.disposeAdopt fn v) r.functionProto 0 JSString.empty JSString.empty

/-- The adopter is a fresh built-in of length zero with an empty name.
It captures the actual callback and value. Calling it forwards the
captured value as its sole argument with undefined as the receiver. -/
theorem adopted (live : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (pending : s.disposed = false) (owner : s.movedTo = none)
    (found : h.objects fn = some f) (callable : f.callable = true) (free : h.objects closure = none)
    (r : Realm) (v : Value) :
    let after := push (capture h r closure fn v) mode o c s (callback mode closure)
    Runs (RealmStages.stageDispatch r) h (disposableMethod r mode .adopt (.object o) [v,.object fn])
      after (.ok v) ∧
    Entry r after closure (.disposeAdopt fn v) JSString.empty 0 false ∧
    ∀ recv args final out,
      Runs (ecmaDispatch initial opts host policy) after (call (.object closure) recv args) final out ↔
      Runs (ecmaDispatch initial opts host policy) after
        (wrap r closure (call (.object fn) .undefined [v])) final out := by
  intro after
  let op := Builtin.disposeAdopt fn v
  let captured := capture h r closure fn v
  have ne : o ≠ closure := by rintro rfl; rw [live] at free; contradiction
  have stack : captured.objects o = some c := by
    simp only [captured,capture,initialized,Heap.get_other _ _ _ _ ne,live]
  have stored : after.objects closure = some
      (builtFunction r op r.functionProto 0 JSString.empty JSString.empty) :=
    (Heap.get_other _ _ _ _ ne.symm).trans (Heap.get_set ..)
  have entry : Entry r after closure op JSString.empty 0 false :=
    ⟨_,stored,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,entry,fun _ _ _ _ => entry.call_iff⟩
  rw [inspect live,brand]
  simp only [body,pending,Bool.false_eq_true,ite_false]
  apply (run_adopt found (v := v)).mpr
  rw [ite_eq_left callable]
  exact .inl ⟨captured,closure,RealmStages.unnamed_function r h closure op r.functionProto 0
    JSString.empty free,.inl ⟨_,(),.here stack brand owner,rfl,rfl⟩⟩

end Ecma262.Runtime.StackConstructors
