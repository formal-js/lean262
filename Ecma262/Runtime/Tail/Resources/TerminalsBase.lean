module

public import Ecma262.Runtime.Tail.Resources.ForwardingDepth
public import Ecma262.Runtime.Tail.Resources.MixedDirect

@[expose] public section

/-! Stack transport through body evaluation. An expression can itself
make a tail call and release its current frame. Only agreement of the
resulting frames is required until the enclosing [[Call]] restores the
caller. Assumptions are local to the dispatch and the heap at entry. -/
namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (stacked Transport)
open Effects (Target PublishedResult)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Flex (δ : Dispatch) (h : Heap) (p : Program α) : Prop :=
  ∀ ⦃ys : ContextStack⦄ ⦃f out⦄, Agreement h.contexts ys → Runs δ h p f out →
    ∃ zs, Agreement f.contexts zs ∧ Runs δ (stacked h ys) p (stacked f zs) out

variable {δ : Dispatch} {h f : Heap} {x : Target} {p : Program α} {k : α → Program β}
  {r : Realm} {stmt : Statement} {xs ys : ContextStack} {out : Outcome Value}

theorem Flex.of_transport (ok : Transport δ h p) : Flex δ h p := by
  intro ys f out agree go
  obtain ⟨eq,run⟩ := ok agree go
  exact ⟨ys,eq.symm ▸ agree,run⟩

theorem Flex.of_stable (ok : Stable p) : Flex δ h p :=
  of_transport (Forwarding.transport ok)

theorem Flex.of_replays (ok : Effects.Replays p p) : Flex δ h p := by
  intro ys f out eq go
  exact ok eq go

theorem Flex.bind (ok : Flex δ h p)
    (next : ∀ {m a}, Runs δ h p m (.ok a) → Flex δ m (k a)) :
    Flex δ h (Program.bind p k) := by
  intro ys f out eq run
  rcases Conventions.question_iff.mp run with ⟨m,v,first,last⟩|⟨e,abrupt,rfl⟩
  · obtain ⟨ms,same,early⟩ := ok eq first
    obtain ⟨zs,agree,late⟩ := next first same last
    exact ⟨zs,agree,early.bind_normal late⟩
  · obtain ⟨zs,agree,go⟩ := ok eq abrupt
    exact ⟨zs,agree,go.bind_abrupt⟩

theorem Flex.capture (ok : Flex δ h p) : Flex δ h p.capture := by
  intro ys f out eq work
  obtain ⟨ans,rfl,go⟩ := ArgumentAudit.captured work
  obtain ⟨zs,agree,moved⟩ := ok eq go
  exact ⟨zs,agree,moved.capture⟩

theorem Flex.expose (ok : Flex δ h p) (r : Realm) : Flex δ h (exposeThrow r p) := by
  intro ys f out eq go
  cases out with
  | ok =>
    obtain ⟨zs,same,work⟩ := ok eq (BufferConstructors.exposed_ok.mp go)
    exact ⟨zs,same,work.expose_normal r⟩
  | error err =>
    obtain ⟨m,raw,ran,post⟩ := CollectionAbrupt.expose_error.mp go
    obtain ⟨zs,same,work⟩ := ok eq ran
    cases raw with
    | fault e =>
      obtain ⟨obj,fresh,rfl,rfl⟩ := post
      exact ⟨zs,same,CollectionAbrupt.expose_error.mpr ⟨_,_,work,obj,fresh,rfl,rfl⟩⟩
    | _ =>
      obtain ⟨rfl,rfl⟩ := post
      exact ⟨zs,same,CollectionAbrupt.expose_error.mpr ⟨_,_,work,rfl,rfl⟩⟩

theorem Flex.finish (ok : Flex δ h stmt) : Flex δ h (CallableAudit.finish stmt) := by
  unfold CallableAudit.finish
  apply ok.bind
  intro m c _
  cases c <;> first | exact of_stable (.finish _) | exact of_stable (.assertion none)

theorem pushed (ctx : ExecutionContext) (same : getActiveScriptOrModule xs = getActiveScriptOrModule ys) :
    Agreement (ctx :: xs) (ctx :: ys) := by
  refine ⟨rfl,?_⟩
  simp only [getActiveScriptOrModule,List.findSome?] at *
  rw [same]

/-- A verified terminal does not rely on the previous frame's function,
realm or lexical environment. It may inherit the active ScriptOrModule.
Both abrupt faults and the reinstatement of the suspended stack matter. -/
structure Terminal (δ : Dispatch) (h : Heap) (x : Target) : Prop where
  live : Forwarding.endTarget h x
  exposed : ∀ {xs f out}, Runs δ (stacked h xs) x.invoke f out → PublishedResult out
  moves : ∀ {xs ys f out}, getActiveScriptOrModule xs = getActiveScriptOrModule ys →
    Runs δ (stacked h xs) x.invoke f out →
    f.contexts = xs ∧ Runs δ (stacked h ys) x.invoke (stacked f ys) out

theorem Terminal.transport (ok : Terminal δ h x) : Transport δ h x.invoke := by
  intro xs ys f out eq go
  exact ok.moves eq.active go

theorem Terminal.call (ok : Terminal δ h x) :
    Runs δ h (Runtime.call (.object x.fn) x.recv x.args) f out ↔ Runs δ h x.invoke f out := by
  obtain ⟨c,obj,yes,_⟩ := ok.live
  simp only [Runtime.call,Bind.bind,CollectionKeys.Methods.read_at obj,yes,ite_true]
  rfl

theorem Terminal.recover (ok : Terminal δ h x)
    (same : getActiveScriptOrModule xs = getActiveScriptOrModule h.contexts) (owner : Realm) :
    Forwarding.saved δ h.contexts (stacked h xs) (exposeThrow owner x.invoke) f out ↔
    Runs δ h x.invoke f out := by
  have inner : ∀ {m ans}, Runs δ (stacked h xs) x.invoke m ans → PublishedResult ans :=
    fun work => ok.exposed work
  simp only [Forwarding.saved,Effects.expose_iff inner]
  constructor
  · rintro ⟨m,go,rfl⟩
    exact (ok.moves same go).2
  · intro go
    obtain ⟨back,moved⟩ := ok.moves same.symm go
    exact ⟨_,moved,by change f = stacked f h.contexts;rw [←back];rfl⟩

/-- A forwarding chain of arbitrary length and callee realms may precede
a verified ECMAScript call. Dispatching and bounded execution agree with
the direct call on every heap and completion. -/
theorem Terminal.agrees {initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {sites : List Forwarding.Site}
    (ok : Terminal (ecmaDispatch initial opts host policy) h x)
    (links : ∀ a ∈ sites, a.live h) :
    Forwarding.Agrees (ecmaDispatch initial opts host policy) h sites x := by
  have ready : Forwarding.Ready h sites x := ⟨links,ok.live⟩
  constructor
  · intro f out
    rw [ok.call]
    cases sites with
    | nil => rfl
    | cons a more =>
      rw [Forwarding.dispatch ready]
      exact ok.recover (Forwarding.inherited_source ..) _
  · intro f out
    rw [←Forwarding.equivalent ready ok.transport,ok.call]
    cases sites with
    | nil => rfl
    | cons a more =>
      rw [Forwarding.dispatch ready]
      exact ok.recover (Forwarding.inherited_source ..) _

end Ecma262.Runtime.Tail.Resources.Terminals
