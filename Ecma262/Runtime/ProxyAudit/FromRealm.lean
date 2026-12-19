module

public import Ecma262.Runtime.ProxyAudit.Setup
public import Ecma262.Runtime.FundamentalConstructors.Realm

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit.Observation
open Invariants
open WeakConstructors (Entry enter active)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r initial : Realm} {h final : Heap} {t u p f : ObjectId} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- A trace whose pointwise boundary obligation fails regardless of
which observation history has been accumulated at its start. -/
def Failure (initial : Realm) (δ : Dispatch) (h : Heap) :=
  ∃ events finish, Trace initial δ (fun _ => False) h events finish ∧
    ∀ seen, ¬obligations δ seen events

theorem Failure.prepend {step : Invocation} (one : realized initial δ step)
    (later : Failure initial δ step.after) : Failure initial δ step.before := by
  obtain ⟨_,_,run,bad⟩ := later
  exact ⟨_,_,.cons (.inl one) run,fun seen ok => bad (advance seen step.event) ok.2⟩

theorem Failure.refutes (bad : Failure initial δ h) : ¬essentialInvariants initial δ h := by
  obtain ⟨_,_,run,failed⟩ := bad
  exact fun ok => failed _ (ok _ _ run).1.2

theorem Example.failure (a : Example h p t u) : Failure initial dispatch h := by
  refine ⟨_,_,a.execution,?_⟩
  intro seen pass
  have closed : (advance seen (.answer p .extensible (.ok false)) p).closed = true :=
    by simp [advance,History.learn]
  have answer := (pass.2.1.2.2 closed (key "x")).mp (List.mem_cons_self ..)
  exact (a.noObservation _).1 answer

theorem constructed (record : Installed r h) (found : h.objects t = some target)
    (seen : h.objects u = some hooks) (free : h.objects p = none) :
    Failure initial dispatch h := by
  obtain ⟨run,ok⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) record found seen free
  obtain ⟨cell,live,_,_,_,enabled,_⟩ := record.ctor.live
  have step : realized initial dispatch ⟨h,h.set p (CollectionConstructors.proxyCell t u target),
      .answer r.proxyConstructor (.construct [.object t,.object u] r.proxyConstructor) (.ok p)⟩ :=
    ⟨⟨rfl,⟨_,live,enabled⟩,Runs.expose_normal _ run⟩,⟨_,live,enabled⟩⟩
  exact Failure.prepend step ok.failure

def Factory (r : Realm) (h : Heap) :=
  ∃ c, h.objects r.objectConstructor = some c ∧ c.realm = some r ∧
    c.flavor = .builtin .objectCtor ∧ c.callable = true

def root (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}

theorem factory (available : Factory r h) (fresh : h.objects t = none) :
    realized initial dispatch ⟨h,h.set t (root r),
      .answer r.objectConstructor (.call .undefined []) (.ok (.object t))⟩ := by
  obtain ⟨_,found,owner,tag,callable⟩ := available
  refine ⟨⟨rfl,⟨_,found,callable⟩,Runs.expose_normal _ ?_⟩,trivial⟩
  apply (StringInstances.invoke_iff found (p := withContext (active r r.objectConstructor)
    (exposeThrow r (ObjectFn.constructor r r.objectConstructor none .undefined))) (by
    simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some]
    rfl)).mpr
  exact withContext_restores _ h ((enter h r r.objectConstructor).set t (root r)) _ _ _
    (Runs.expose_normal _ (.step (.alloc fresh) .done))

def block (h : Heap) (r : Realm) (o : ObjectId) (k : Key) (v : Value) :=
  made (h.set o (root r)) o k v

theorem elsewhere (ne : u ≠ t) (r : Realm) (k : Key) (v : Value) :
    (block h r t k v).objects u = h.objects u :=
  (other ne _ _).trans (Heap.get_other _ _ _ _ ne)

theorem preceded (available : Factory r h) (fresh : h.objects t = none) (k : Key) (v : Value)
    (tail : Failure initial dispatch (block h r t k v)) :
    Failure initial dispatch h := by
  let d : Descriptor := ⟨.data (some v) (some false),some true,some false⟩
  let g := h.set t (root r)
  have valid := Heap.get_set h t (root r)
  have seen := Heap.get_set g t blank
  have put := Heap.get_set (g.set t blank) t (marked k v)
  have reset : realized initial dispatch ⟨g,g.set t blank,.answer t (.setProto none) (.ok true)⟩ :=
    ⟨⟨rfl,⟨_,valid,rfl⟩,Runs.expose_normal _
      (.step (.invoke valid (body := ordinarySetPrototypeOf t (root r) none)
        rfl (.step (.write valid) .done)) .done)⟩,trivial⟩
  have define : realized initial dispatch ⟨g.set t blank,(g.set t blank).set t (marked k v),
      .answer t (.defineOwn k d) (.ok true)⟩ :=
    ⟨⟨rfl,⟨_,seen,rfl⟩,Runs.expose_normal _
      (.step (.invoke seen (body := saveChange t blank (true,(marked k v).base))
        rfl (.step (.write seen) .done)) .done)⟩,trivial⟩
  have prevent : realized initial dispatch ⟨(g.set t blank).set t (marked k v),made g t k v,
      .answer t .prevent (.ok true)⟩ :=
    ⟨⟨rfl,⟨_,put,rfl⟩,Runs.expose_normal _
      (.step (.invoke put (body := saveChange t (marked k v)
        (true,(marked k v).base.preventExtensions)) rfl (.step (.write put) .done)) .done)⟩,trivial⟩
  exact Failure.prepend (factory available fresh)
    (Failure.prepend reset (Failure.prepend define (Failure.prepend prevent tail)))

/-- The counterexample starts in an arbitrary installed heap. All eleven
steps use actual essential-method invocations, including two Object()
calls, setting both prototypes to null, both definitions, both preventions,
construction, IsExtensible and OwnPropertyKeys. No additional host
interface is used. -/
theorem from_realm (record : Installed r h)
    (object : FundamentalConstructors.Installed r h .object)
    (fresh : Fresh h p t u) : ¬essentialInvariants initial dispatch h := by
  let first := block h r t (key "x") .undefined
  let ready := block first r u (key "getOwnPropertyDescriptor") (.number (.ofInt 1))
  have start : Factory r h := by
    obtain ⟨_,found,owner,tag,callable,_⟩ := object.present
    exact ⟨_,found,owner,tag,callable⟩
  have next : Factory r first := by
    obtain ⟨c,live,rest⟩ := start
    have ne : r.objectConstructor ≠ t := by
      intro eq
      have bad := live.symm.trans ((congrArg h.objects eq).trans fresh.fn)
      cases bad
    exact ⟨c,(elsewhere ne _ _ _).trans live,rest⟩
  have forward (i : ObjectId) (it : i ≠ t) (iu : i ≠ u) :
      ready.objects i = h.objects i := (elsewhere iu _ _ _).trans (elsewhere it _ _ _)
  have installed : Installed r ready := by
    apply record.extension
    intro i c old
    have ne (j) (free : h.objects j = none) : i ≠ j := by rintro rfl; simp [old] at free
    exact (forward i (ne _ fresh.fn) (ne _ fresh.obj)).trans old
  have saved : ready.objects t = some target :=
    (elsewhere fresh.ofn.symm _ _ _).trans (Heap.get_set ..)
  have hooksReady : ready.objects u = some hooks := Heap.get_set ..
  have unused := (forward p fresh.fp.symm fresh.op.symm).trans fresh.proxy
  apply Failure.refutes
  apply preceded start fresh.fn (key "x") .undefined
  exact preceded next ((elsewhere fresh.ofn _ _ _).trans fresh.obj)
    (key "getOwnPropertyDescriptor") (.number (.ofInt 1))
    (constructed installed saved hooksReady unused)

end Ecma262.Runtime.ProxyAudit.Observation
