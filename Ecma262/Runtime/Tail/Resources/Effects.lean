module

public import Ecma262.Runtime.Tail.Resources.EffectsForward

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Effects.Route
open WeakConstructors (active enter wrap Entry)
open FunctionPrototype (Op)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

variable {a : Route} {h final : Heap} {x : Target} {out : Outcome Value}
  {opts : ScriptSyntax.Options} {initial : Realm} {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch initial opts host policy

/-- Both objects are live in the *same* object store. They need not
belong to the same realm. No premise assumes an execution of either one. -/
structure Ready (a : Route) (opts : ScriptSyntax.Options) (h : Heap) : Prop where
  caller : Entry a.realm h a.fn .functionCall Op.call.label 1 false
  diff : a.last.fn ≠ a.fn
  endpoint : ∃ c code, h.objects a.last.fn = some c ∧ c.callable = true ∧
    c.realm = some a.owner ∧ c.flavor = .builtin code ∧
    a.terminal = builtinCall a.owner a.last.fn code a.last.recv a.last.args opts

theorem Ready.entered (ok : a.Ready opts h) : a.Ready opts (enter h a.realm a.fn) :=
  ⟨⟨ok.caller.live⟩,ok.diff,ok.endpoint⟩

theorem Ready.live (ok : a.Ready opts h) (n : Nat) :
    ∃ c, h.objects (a.last.through a.fn n).fn = some c ∧ c.callable = true := by
  cases n with
  | zero =>
    obtain ⟨c,_,found,yes,_⟩ := ok.endpoint
    exact ⟨_,found,yes⟩
  | succ =>
    obtain ⟨c,found,_,_,yes,_⟩ := ok.caller.live
    exact ⟨c,found,yes⟩

theorem Ready.terminal (ok : a.Ready opts h) :
    Runs machine h a.last.invoke final out ↔
      Runs machine h (wrap a.owner a.last.fn a.terminal) final out := by
  obtain ⟨c,code,found,_,owner,tag,term⟩ := ok.endpoint
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active,term]

theorem Ready.caller_iff (ok : a.Ready opts h) (x : Target) :
    Runs machine h (x.via a.fn).invoke final out ↔
      Runs machine h (wrap a.realm a.fn (functionCall (.object x.fn) x.recv x.args)) final out := by
  obtain ⟨c,found,owner,tag,_⟩ := ok.caller.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
  rfl

theorem Ready.published (ok : a.Ready opts h) (n : Nat)
    (run : Runs machine h (a.last.through a.fn n).invoke final out) : PublishedResult out := by
  cases n with
  | zero =>
    obtain ⟨_,work,_⟩ := GlobalAudit.restored.mp (ok.terminal.mp run)
    exact exposed work
  | succ n =>
    obtain ⟨_,work,_⟩ := GlobalAudit.restored.mp
      ((ok.caller_iff (a.last.through a.fn n)).mp run)
    exact exposed work

private theorem once (ok : a.Ready opts h) (n : Nat) :
    Runs machine h (a.last.through a.fn (n+1)).invoke final out ↔
    Runs machine h (withContext (active a.realm a.fn)
      (a.last.through a.fn n).invoke) final out := by
  let x := a.last.through a.fn n
  have inner : ∀ {f result}, Runs machine (enter h a.realm a.fn)
      (functionCall (.object x.fn) x.recv x.args) f result → PublishedResult result := by
    intro f result step
    obtain ⟨c,found,yes⟩ := ok.live n
    have b : Runs machine h (a.loop.layer (x.via a.fn) Target.invoke)
        {f with contexts := h.contexts} result :=
      (forward_layer a x).symm ▸ GlobalAudit.restored.mpr ⟨_,step,rfl⟩
    obtain ⟨_,run,_⟩ := GlobalAudit.restored.mp ((forwarding a x found yes Target.invoke).mp b)
    exact ok.entered.published n run
  rw [Target.through,ok.caller_iff,wrap]
  obtain ⟨c,found,yes⟩ := ok.live n
  rw [← forwarding a x found yes Target.invoke,forward_layer,GlobalAudit.restored,
    GlobalAudit.restored]
  apply exists_congr
  intro m
  apply and_congr_left
  intro _
  exact expose_iff inner

/-- An arbitrary number of real [[Call]] dispatches to the installed
Function.prototype.call, including their exception boundaries, agree
with the loop. Only the final built-in needs a stability proof. -/
theorem invocation (ok : a.Ready opts h) (safe : Stable a.terminal) (n : Nat) :
    Runs machine h (a.last.through a.fn n).invoke final out ↔
      Runs machine h (a.loop.execute .bounded (a.last.through a.fn n)) final out := by
  induction n generalizing h final with
  | zero =>
    rw [Family.nested (compatible safe),Target.through,end_layer ok.diff,ok.terminal]
  | succ n ih =>
    obtain ⟨c,found,yes⟩ := ok.live n
    rw [once ok,Family.nested (compatible safe),Target.through,forwarding a _ found yes,
      GlobalAudit.restored,GlobalAudit.restored]
    apply exists_congr
    intro mid
    apply and_congr_left
    intro _
    exact ih ok.entered

/-- The first call performs a public property lookup. The argument vector
supplies the receivers of the subsequent calls, finishing at a.last. -/
theorem public_call (ins : FunctionPrototype.Installed a.realm h)
    (linked : FunctionPrototype.Link a.realm h .call a.fn)
    (distinct : a.last.fn ≠ a.fn)
    (live : ∃ c code, h.objects a.last.fn = some c ∧ c.callable = true ∧
      c.realm = some a.owner ∧ c.flavor = .builtin code ∧
      a.terminal = builtinCall a.owner a.last.fn code a.last.recv a.last.args opts)
    (safe : Stable a.terminal) (n : Nat) :
    let x := a.last.through a.fn n
    Runs machine h (FunctionPrototype.publicCall a.realm .call
      (.object x.fn) (x.recv :: x.args)) final out ↔
    Runs machine h (a.loop.execute .bounded (x.via a.fn)) final out := by
  intro x
  have ok : a.Ready opts h := ⟨linked.2,distinct,live⟩
  have read := FunctionPrototype.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins linked
  unfold FunctionPrototype.publicCall
  rw [show (@Bind.bind Program _ Value Value) = Program.bind from rfl,ProxyAudit.exact_bind read,
    linked.2.call_iff]
  exact (ok.caller_iff x).symm.trans (invocation ok safe (n+1))

/-- A forwarder has no ScriptOrModule of its own. Once the callee
is active, the forwarder's presence cannot affect a stable body. -/
private theorem remove (δ : Dispatch) (safe : Stable a.terminal) :
    Runs δ h (withContext (active a.realm a.fn) (wrap a.owner a.last.fn a.terminal)) final out ↔
    Runs δ h (wrap a.owner a.last.fn a.terminal) final out := by
  let frame := active a.owner a.last.fn
  let forwarder := active a.realm a.fn
  have agreement : Agreement (frame :: forwarder :: h.contexts) (frame :: h.contexts) :=
    ⟨rfl,rfl⟩
  simp only [wrap,GlobalAudit.restored]
  constructor
  · rintro ⟨_,⟨m,work,rfl⟩,rfl⟩
    obtain ⟨_,replayed⟩ := safe.expose a.owner
      (h := {h with contexts := frame :: forwarder :: h.contexts}) agreement work
    exact ⟨_,replayed,rfl⟩
  · rintro ⟨m,work,rfl⟩
    obtain ⟨_,replayed⟩ := safe.expose a.owner
      (h := {h with contexts := frame :: h.contexts}) agreement.symm work
    exact ⟨_,⟨_,replayed,rfl⟩,rfl⟩

/-- The property accesses, callability checks and exception publication
at all intermediate calls leave the final heap and outcome exactly
those of invoking the last built-in directly. -/
theorem terminal_iff (ok : a.Ready opts h) (safe : Stable a.terminal) (n : Nat) :
    Runs machine h (a.loop.execute .bounded (a.last.through a.fn n)) final out ↔
      Runs machine h (wrap a.owner a.last.fn a.terminal) final out := by
  induction n generalizing h final with
  | zero => rw [Target.through,Family.nested (compatible safe),end_layer ok.diff]
  | succ n ih =>
    obtain ⟨c,found,yes⟩ := ok.live n
    rw [Family.nested (compatible safe),Target.through,forwarding a _ found yes,
      ← remove machine safe,GlobalAudit.restored,GlobalAudit.restored]
    apply exists_congr
    intro m
    apply and_congr_left
    intro _
    exact ih ok.entered


theorem compact_again (s : ContextStack) :
    inheritedFrame (inheritedFrame s) = inheritedFrame s := by
  induction s with
  | nil => rfl
  | cons frame rest ih =>
    cases e : frame.origin <;> simp [inheritedFrame,e,ih]

/-- After every positive number of transfers the only remaining
predecessor, if present, is the nearest source on the suspended stack.
The payload of the heap has not changed. This constructs actual step
derivations, independently of termination of the last built-in. -/
theorem path (δ : Dispatch) (ok : a.Ready opts h) (remaining elapsed : Nat) :
    let target := a.last.through a.fn remaining
    let first := a.last.through a.fn (remaining + (elapsed+1))
    Family.Entry δ a.loop h first (elapsed+1)
      {h with contexts := a.loop.frame target :: inheritedFrame h.contexts} target := by
  induction elapsed generalizing remaining with
  | zero =>
    let target := a.last.through a.fn remaining
    obtain ⟨c,found,yes⟩ := ok.live remaining
    have head : a.loop.frame (target.via a.fn) = active a.realm a.fn := by
      simp only [loop,calls,frame,Target.via,ite_true]
    have work := (transfer (δ := δ) a target found yes _ _).mpr ⟨rfl,rfl⟩
    refine Family.Entry.next .start (Family.transfer.mpr ?_)
    rw [Nat.add_one,Target.through,show a.loop.frame ((a.last.through a.fn remaining).via a.fn)
      = active a.realm a.fn from head]
    exact ⟨_,work,rfl⟩
  | succ elapsed ih =>
    let target := a.last.through a.fn remaining
    obtain ⟨c,found,yes⟩ := ok.live remaining
    have head : a.loop.frame (target.via a.fn) = active a.realm a.fn := by
      simp only [loop,calls,frame,Target.via,ite_true]
    let saved := {h with contexts := inheritedFrame h.contexts}
    have work := (transfer (δ := δ) (h := saved) a target found yes _ _).mpr ⟨rfl,rfl⟩
    have prev := ih (remaining+1)
    dsimp only at prev ⊢
    rw [Nat.add_succ remaining (elapsed+1),← Nat.succ_add]
    refine Family.Entry.next prev (Family.transfer.mpr ?_)
    rw [Target.through,show a.loop.frame ((a.last.through a.fn remaining).via a.fn)
      = active a.realm a.fn from head]
    refine ⟨_,work,?_⟩
    change _ = {h with contexts := a.loop.frame target :: inheritedFrame (inheritedFrame h.contexts)}
    rw [compact_again]

end Ecma262.Runtime.Tail.Resources.Effects.Route
