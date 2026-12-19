module

public import Ecma262.Runtime.Tail.Resources.ForwardingBase

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open WeakConstructors (active enter wrap)
open Effects (Target Mode PublishedResult)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {a b : Site} {more : List Site} {x : Target} {h f : Heap} {δ : Dispatch}
  {c : Cell} {out : Outcome Value} {mode : Mode} {base : ContextStack}
  {opts : ScriptSyntax.Options} {initial : Realm} {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch initial opts host policy

def saved (δ : Dispatch) (base : ContextStack) (h : Heap) (p : Program Value) (f : Heap)
    (out : Outcome Value) := ∃ m, Runs δ h p m out ∧ f = stacked m base

def frames (m : Mode) : ContextStack → List Site → ContextStack
  | xs, [] => xs
  | xs, a :: more => frames m (m.keep (a.frame :: xs)) more

def lastRealm : Realm → List Site → Realm
  | r, [] => r
  | _, a :: more => lastRealm a.realm more

theorem expose_congr {p q : Program Value} {r : Realm}
    (eq : ∀ {m res}, Runs δ h p m res ↔ Runs δ h q m res) :
    Runs δ h (exposeThrow r p) f out ↔ Runs δ h (exposeThrow r q) f out := by
  cases out with
  | ok => rw [BufferConstructors.exposed_ok,BufferConstructors.exposed_ok,eq]
  | error =>
    simp only [CollectionAbrupt.expose_error,eq]

theorem enter_iff (link : a.live h) (x : Target) :
    Runs machine h (x.via a.fn).invoke f out ↔
    Runs machine h (wrap a.realm a.fn (functionCall (.object x.fn) x.recv x.args)) f out := by
  obtain ⟨c,found,owner,tag,_⟩ := link.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
  rfl

/-- Once the first wrapper has published an error, outer wrappers do
not change the error object or expose a fault in a different realm. -/
theorem published (link : a.live h)
    (work : Runs machine h (x.via a.fn).invoke f out) : PublishedResult out := by
  obtain ⟨_,run,_⟩ := GlobalAudit.restored.mp ((enter_iff link _).mp work)
  exact Effects.exposed run

theorem peel (link : a.live h) (found : h.objects x.fn = some c) (yes : c.callable = true) :
    Runs machine h (x.via a.fn).invoke f out ↔
    saved machine h.contexts (enter h a.realm a.fn) (exposeThrow a.realm x.invoke) f out := by
  rw [enter_iff link,wrap,GlobalAudit.restored,saved]
  apply exists_congr
  intro m
  apply and_congr_left
  intro _
  apply expose_congr
  intro g res
  have same : functionCall (.object x.fn) x.recv x.args =
      Program.bind (hop (x.via a.fn)) exit := source (x.via a.fn)
  rw [same]
  exact ProxyAudit.exact_bind (hop_exact a x found yes)

theorem saved_peel (link : a.live h) (found : h.objects x.fn = some c) (yes : c.callable = true) :
    saved machine base h (x.via a.fn).invoke f out ↔
    saved machine base (enter h a.realm a.fn) (exposeThrow a.realm x.invoke) f out := by
  unfold saved
  simp only [peel link found yes,saved]
  constructor
  · rintro ⟨_,⟨m,go,rfl⟩,rfl⟩
    exact ⟨m,go,rfl⟩
  · rintro ⟨m,go,rfl⟩
    exact ⟨_,⟨m,go,rfl⟩,rfl⟩

theorem unwrap (ready : Ready h more x) (r : Realm) :
    saved machine base h (exposeThrow r (around x more).invoke) f out ↔
    saved machine base (stacked h (frames .growing h.contexts more))
      (exposeThrow (lastRealm r more) x.invoke) f out := by
  induction more generalizing h r with
  | nil => exact Iff.rfl
  | cons a more ih =>
    obtain ⟨c,found,yes⟩ := ready.tail.live
    have eq : saved machine base h (exposeThrow r ((around x more).via a.fn).invoke) f out ↔
        saved machine base h ((around x more).via a.fn).invoke f out := by
      apply exists_congr
      intro m
      apply and_congr_left
      intro _
      exact Effects.expose_iff (published ready.head)
    rw [around,eq,saved_peel ready.head found yes]
    exact ih (ready.tail.stack (a.frame :: h.contexts)) a.realm

/-- This normalization is exact for all finite completions, even if the
endpoint relies on an unusual host hook or looks at its whole caller stack. -/
theorem dispatch (ready : Ready h (a :: more) x) :
    Runs machine h (around x (a :: more)).invoke f out ↔
    saved machine h.contexts (stacked h (frames .growing h.contexts (a :: more)))
      (exposeThrow (lastRealm a.realm more) x.invoke) f out := by
  obtain ⟨c,found,yes⟩ := ready.tail.live
  rw [around,peel ready.head found yes]
  exact unwrap (ready.tail.stack (a.frame :: h.contexts)) _

end Ecma262.Runtime.Tail.Resources.Forwarding
