module

public import Ecma262.Runtime.StackConstructors.History.Actions
public import Ecma262.Runtime.StackConstructors.History.Override

@[expose] public section

namespace Ecma262.Runtime.StackConstructors.History
open WeakConstructors (enter wrap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {initial r : Realm} {h mid final : Heap} {o : ObjectId} {mode : Bool} {δ : Dispatch}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {events : List DisposableMethod} {c : Cell} {s : DisposableSlots} {args : List Value}

/-- The two states are exclusive throughout any projected prefix. The
initial identity may come from new or from the result of a move. -/
theorem states (initial : state mode o h = some false)
    (trace : Trace δ mode o h final events) :
    (state mode o final = some false ↔ .move ∉ events ∧ .dispose ∉ events) ∧
    (state mode o final = some true ↔ .move ∈ events ∨ .dispose ∈ events) ∧
    (state mode o final = some false ∨ state mode o final = some true) ∧
    ¬ (state mode o final = some false ∧ state mode o final = some true) := by
  refine ⟨trace.pending initial,?_⟩
  rw [trace.state_after initial]
  simp [closes,List.any_eq_true]
  grind

theorem direct (installed : Record r h mode) (free : h.objects o = none) (args : List Value) :
    let start := create h o (r.disposableProto mode) mode
    let δ := ecmaDispatch initial opts host policy
    Runs δ h (construct (r.disposableConstructor mode) args) start (.ok o) ∧
    state mode o start = some false ∧
    ∀ later history, Trace δ mode o start later history →
      (state mode o later = some false ↔ .move ∉ history ∧ .dispose ∉ history) ∧
      Runs δ later (disposableMethod r mode .disposed (.object o) []) later
        (.ok (.boolean (closes history))) := by
  intro start δ
  have born : state mode o start = some false :=
    observe (Heap.get_set ..) (shape (r.disposableProto mode) mode).2.2.2.1
  exact ⟨installed.new free _,born,fun _ _ trace => ⟨trace.pending born,trace.getter born⟩⟩

/-- The terminal trace of a pending disposal starts *before* the
callbacks. They may reenter, throw, or mutate the ordinary properties
of the stack. Their projected trace need not be empty. -/
theorem closing (found : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (run : Runs δ h (disposableMethod r mode .dispose (.object o) args waiter) final out)
    (nested : ∀ atEntry pending, Runs δ h (beginDispose mode o) atEntry (.ok pending) →
      Runs δ atEntry (continueDispose r waiter pending) final out →
      Trace δ mode o atEntry final events) :
    Trace δ mode o h final (.dispose :: events) ∧ state mode o final = some true := by
  obtain ⟨atEntry,pending,start,rest⟩ := (invocation found brand).mp run
  have callbacks := nested atEntry pending start rest
  exact ⟨(Trace.dispose start).thenDo callbacks,callbacks.irreversible
    (after_begin (observe found brand) start)⟩

/-- NewPromiseCapability is a separate segment. A failure there has
no intrinsic stack entry. The body starts only after successful setup.
The body trace includes its closure before either possible async tail. -/
theorem asynchronous (initial : state true o h = some false)
    (run : Runs δ h (action r true .dispose (.object o) args) final out)
    (setup : ∀ before result, Runs δ h (newIntrinsicCapability r) before result →
      slots true o before = slots true o h) :
    (∃ err, Runs δ h (newIntrinsicCapability r) final (.error err) ∧ out = .error err ∧
      state true o final = some false) ∨
    (∃ cap stack mid work, out = .ok (.object cap.promise) ∧
      Trace δ true o h mid [.dispose] ∧ state true o mid = some true ∧
      Tail δ r cap stack work mid final) := by
  rcases async_entry.mp run with ⟨before,cap,ctx,made,_,started,answer⟩|⟨err,bad,answer⟩
  · have beginning : Trace δ true o h before [] := .ambient (.execution made) (setup _ _ made)
    obtain ⟨_,_,live,brand,_⟩ := branded (beginning.state_after initial)
    obtain ⟨mid,work,trace,marked,tail⟩ := async_body live brand started
    exact .inr ⟨cap,before.contexts,mid,work,answer,beginning.thenDo trace,marked,tail⟩
  · refine .inl ⟨err,bad,answer,?_⟩
    unfold state; rw [setup _ _ bad]; exact initial

/-- Conversely the symbol alias closes a fresh synchronous instance
without using the string name. The program performs a real inherited
Get and calls the method through its own realm and execution context. -/
theorem symbol_call (installed : Record r h false) (free : h.objects o = none) :
    let start := create h o (r.disposableProto false) false
    let after := mark start false o (cell (r.disposableProto false) false) {}
    let δ := ecmaDispatch initial opts host policy
    Runs δ h (construct (r.disposableConstructor false)) start (.ok o) ∧
    Runs δ start (invokeValue r (.object o) (.sym r.disposeSymbol)) after (.ok .undefined) ∧
    Trace δ false o start after [.dispose] ∧ state false o after = some true := by
  intro start after δ
  have live : start.objects o = some (cell (r.disposableProto false) false) := Heap.get_set ..
  obtain ⟨method,alias,_,entry⟩ := installed.disposer
  obtain ⟨fresh,typed,_,brand,_⟩ := shape (r.disposableProto false) false
  have begin : Runs δ start (beginDispose false o) after (.ok (some [])) :=
    (begin_iff live brand).mpr ⟨rfl,rfl⟩
  refine ⟨installed.new free [],?_,.dispose begin,after_begin (observe live brand) begin⟩
  have get : Runs δ start (getV r (.object o) (.sym r.disposeSymbol)) start (.ok (.object method)) :=
    installed.inherited live fresh typed (unchanged (installed.proto_ne free)) alias .done
  apply Runs.bind_normal get
  apply invoked (op := .dispose) (entry.after (unchanged (entry.fresh_ne free)))
    (final := mark (enter start r method) false o (cell (r.disposableProto false) false) {})
    (recv := .object o) (args := [])
  have inside : (enter start r method).objects o = some (cell (r.disposableProto false) false) :=
    live
  exact .step (.read inside) (.step (.write inside) .done)

end Ecma262.Runtime.StackConstructors.History
