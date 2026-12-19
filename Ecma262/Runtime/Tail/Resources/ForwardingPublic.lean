module

public import Ecma262.Runtime.Tail.Resources.ForwardingGenerator

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open WeakConstructors (active enter wrap)
open Effects (Target Mode)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {opts : ScriptSyntax.Options} {initial : Realm} {host : Host} {policy : Option Sort.Policy}
  {δ : Dispatch} {h f : Heap} {a : Site} {x : Target} {sites : List Site}
  {r : Realm} {op : Builtin} {out : Outcome Value} {xs : ContextStack}
local notation "machine" => ecmaDispatch initial opts host policy

theorem inherited_source (sites : List Site) (xs : ContextStack) (mode : Mode) :
    getActiveScriptOrModule (frames mode xs sites) = getActiveScriptOrModule xs := by
  induction sites generalizing xs with
  | nil => rfl
  | cons a more ih =>
    rw [frames,ih,← (Mode.kept mode (a.frame :: xs)).active]
    rfl

private theorem at_source (xs : ContextStack) (r : Realm) (fn : ObjectId)
    (same : getActiveScriptOrModule xs = getActiveScriptOrModule h.contexts) :
    Agreement (active r fn :: xs) (active r fn :: h.contexts) := ⟨rfl,same⟩

theorem discharge (code : PromiseAudit.Code r h x.fn op)
    (body : Transport machine h (builtinCall r x.fn op x.recv x.args opts))
    (same : getActiveScriptOrModule xs = getActiveScriptOrModule h.contexts) (owner : Realm) :
    saved machine h.contexts (stacked h xs) (exposeThrow owner x.invoke) f out ↔
    Runs machine h (call (.object x.fn) x.recv x.args) f out := by
  have live : PromiseAudit.Code r (stacked h xs) x.fn op := ⟨code.live⟩
  have inner : ∀ {m res}, Runs machine (stacked h xs) x.invoke m res →
      Effects.PublishedResult res := by
    intro m res go
    obtain ⟨_,work,_⟩ := GlobalAudit.restored.mp ((invoke live).mp go)
    exact Effects.exposed work
  have sameStack := at_source xs r x.fn same
  rw [code.call_iff,PromiseAudit.active,GlobalAudit.restored]
  simp only [saved,Effects.expose_iff inner,invoke live,wrap,GlobalAudit.restored]
  constructor
  · rintro ⟨_,⟨m,work,rfl⟩,rfl⟩
    exact ⟨_,((body.expose r) sameStack work).2,rfl⟩
  · rintro ⟨m,work,rfl⟩
    exact ⟨_,⟨_,((body.expose r) sameStack.symm work).2,rfl⟩,rfl⟩

/-- Full dispatch, compact loop and direct Call, including every finite
error case. This is also useful for lifting a pre-existing single-call
derivation into both implementations of a chain. -/
structure Agrees (δ : Dispatch) (h : Heap) (sites : List Site) (x : Target) : Prop where
  original : ∀ {f out}, Runs δ h (around x sites).invoke f out ↔
    Runs δ h (call (.object x.fn) x.recv x.args) f out
  compact : ∀ {f out}, Runs δ h (run .bounded (around x sites)) f out ↔
    Runs δ h (call (.object x.fn) x.recv x.args) f out

theorem direct (ready : Ready h sites x) (code : PromiseAudit.Code r h x.fn op)
    (body : Transport machine h (builtinCall r x.fn op x.recv x.args opts)) :
    Agrees machine h sites x := by
  have first : ∀ {f out}, Runs machine h (around x sites).invoke f out ↔
      Runs machine h (call (.object x.fn) x.recv x.args) f out := by
    intro f out
    cases sites with
    | nil =>
      rw [around,invoke code,code.call_iff]
      rfl
    | cons a more =>
      rw [dispatch ready]
      exact discharge code body (inherited_source ..) _
  exact ⟨first,(equivalent ready (builtin code body)).symm.trans first⟩

/-- A real initial property lookup, before any forwarding or release. -/
theorem public_iff (installed : FunctionPrototype.Installed a.realm h)
    (method : FunctionPrototype.Link a.realm h .call a.fn) :
    Runs machine h (FunctionPrototype.publicCall a.realm .call (.object x.fn) (x.recv :: x.args))
      f out ↔ Runs machine h (x.via a.fn).invoke f out := by
  have lookup := FunctionPrototype.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) installed method
  change Runs _ _ (Program.bind (get a.realm.functionProto (FunctionPrototype.Op.call.key a.realm))
    (fun v => call v (.object x.fn) (x.recv :: x.args))) _ _ ↔ _
  rw [ProxyAudit.exact_bind lookup,method.2.call_iff,enter_iff (a := a) method.2]
  rfl

theorem Agrees.public (ok : Agrees machine h (a :: sites) x)
    (installed : FunctionPrototype.Installed a.realm h)
    (method : FunctionPrototype.Link a.realm h .call a.fn) :
    let y := around x sites
    Runs machine h (FunctionPrototype.publicCall a.realm .call (.object y.fn) (y.recv :: y.args))
      f out ↔ Runs machine h (run .bounded (around x (a :: sites))) f out := by
  intro y
  exact (public_iff (a := a) installed method).trans (ok.original.trans ok.compact.symm)

end Ecma262.Runtime.Tail.Resources.Forwarding
