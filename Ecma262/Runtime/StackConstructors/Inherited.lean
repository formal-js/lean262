module

public import Ecma262.Runtime.StackConstructors.Methods

@[expose] public section

namespace Ecma262.Runtime.StackConstructors
open StandardObjects
open WeakConstructors (enter wrap Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {mode : Bool} {op : DisposableMethod}
  {o fn : ObjectId} {args : List Value} {recv v : Value} {c : Cell}

/-- The ordinary lookup at a fresh instance reaches the actual installed
descriptor. Only the prototype's heap cell needs to survive the allocation. -/
theorem Record.inherited (installed : Record r h mode)
    (live : final.objects o = some c) (fresh : Instances.FreshOrdinary c (r.disposableProto mode))
    (typed : c.typedArray = none) (same : final.objects (r.disposableProto mode) = h.objects (r.disposableProto mode))
    {key : Key} {prop : Property} (data : own h (r.disposableProto mode) key = some prop)
    (result : Runs (ecmaDispatch initial opts host policy) final
      (match prop.fields with
      | .data value _ => .done value
      | .accessor none _ => .done .undefined
      | .accessor (some fn) _ => call (.object fn) (.object o)) final (.ok v)) :
    Runs (ecmaDispatch initial opts host policy) final (get o key) final (.ok v) := by
  obtain ⟨pc,seen,flavor,untyped,_⟩ := installed.ordinary
  obtain ⟨ordinary,proto,_,empty,_⟩ := fresh
  simp only [own,seen,Option.bind_some] at data
  refine .step (.invoke live (body := ordinaryGet o key (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody]
  refine .step (.invoke live (body := .done none) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody,empty]
  refine .step (.invoke live (body := .done (some (r.disposableProto mode))) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody,proto]
  refine .step (.invoke (same.trans seen) (body := ordinaryGet (r.disposableProto mode) key (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody]
  refine .step (.invoke (same.trans seen) (body := .done (some prop)) ?_ .done) result
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody,data]

theorem Record.proto_ne (installed : Record r h mode)
    (free : h.objects o = none) : r.disposableProto mode ≠ o := by
  obtain ⟨pc,seen,_⟩ := installed.ordinary
  rintro rfl
  rw [free] at seen
  contradiction


theorem unchanged {p : ObjectId} (apart : fn ≠ o) : (create h o p mode).objects fn = h.objects fn :=
  (Heap.get_other _ _ _ _ apart).trans (Heap.get_other _ _ _ _ apart)

theorem invoked (entry : Entry r h fn (.disposable mode op) (title mode op) op.arity false)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r fn)
      (action r mode op recv args) final (.ok v)) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args)
      {final with contexts := h.contexts} (.ok v) :=
  (method_call entry).mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

/-- After construction, both inherited properties return precisely the
same function. Calling either executes the same algorithm and realm. -/
theorem Record.alias_call (installed : Record r h mode) (fresh : h.objects o = none)
    (args : List Value) :
    let after := create h o (r.disposableProto mode) mode
    let δ := ecmaDispatch initial opts host policy
    Runs δ h (construct (r.disposableConstructor mode)) after (.ok o) ∧
    ∃ method, Runs δ after (get o (.sym (symbol r mode))) after (.ok (.object method)) ∧
      Runs δ after (get o (.str (DisposableMethod.dispose.name mode))) after (.ok (.object method)) ∧
      ∀ final out, Runs δ after (call (.object method) (.object o) args) final out ↔
        Runs δ after (wrap r method (action r mode .dispose (.object o) args)) final out := by
  intro after δ
  have live : after.objects o = some (cell (r.disposableProto mode) mode) := Heap.get_set ..
  obtain ⟨method,alias,desc,entry⟩ := installed.disposer
  obtain ⟨plain,typed,_⟩ := shape (r.disposableProto mode) mode
  have same : after.objects (r.disposableProto mode) = h.objects (r.disposableProto mode) :=
    unchanged (installed.proto_ne fresh)
  exact ⟨installed.new fresh [],method,installed.inherited live plain typed same alias .done,
    installed.inherited live plain typed same desc .done,
    fun _ _ => method_call (op := .dispose) (mode := mode)
      (entry.after (unchanged (entry.fresh_ne fresh)))⟩

/-- The disposed accessor calls the builtin with the stack instance
as receiver. Its presence on the prototype does not brand the prototype. -/
theorem Record.get_disposed (installed : Record r h mode) (fresh : h.objects o = none) :
    let after := create h o (r.disposableProto mode) mode
    Runs (ecmaDispatch initial opts host policy) after (get o (key "disposed")) after
      (.ok (.boolean false)) := by
  intro after
  obtain ⟨method,desc,entry⟩ := installed.methods .disposed
  have live : after.objects o = some (cell (r.disposableProto mode) mode) := Heap.get_set ..
  obtain ⟨plain,typed,_,brand,_⟩ := shape (r.disposableProto mode) mode
  apply installed.inherited live plain typed (unchanged (installed.proto_ne fresh)) desc
  apply invoked (entry.after (final := after) (unchanged (entry.fresh_ne fresh)))
    (final := enter after r method) (recv := .object o) (args := [])
  simp [action]
  exact (disposed (h := enter after r method) live brand).mpr ⟨rfl,rfl⟩

theorem Record.unbranded (installed : Record r h mode) (op : DisposableMethod)
    (args : List Value) (waiter : Option AwaitOp) :
    Runs δ h (disposableMethod r mode op (.object (r.disposableProto mode)) args waiter) h
      (.error (.fault .typeError)) := by
  obtain ⟨pc,live,_,_,_,noSync,noAsync,_⟩ := installed.ordinary
  rw [inspect live,show pc.stackSlots mode = none from by
    cases mode <;> assumption]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.StackConstructors
