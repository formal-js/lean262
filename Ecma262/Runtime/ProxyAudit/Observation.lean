module

public import Ecma262.Runtime.ProxyAudit.Reentrant

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit.Observation
open Invariants
open TemplateAudit (Exact)
open CollectionConstructors (proxyCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-!
The own-key clause at spec.html:3081 and the warning at :15770.
An ordinary target has a single non-configurable key and is closed.
The closed, null-prototype handler supplies only a frozen, non-callable property named
getOwnPropertyDescriptor. No synthetic host dispatch is involved.

The formal interpretation of "observable using [[GetOwnProperty]]" in
Invariants.observableOwn requires a possible *normal* property description
on that object in the resulting heap. The following execution separates
that interpretation from the algorithm's target-based checks.
-/

def target : Cell :=
  {base := ((Ordinary.create none).put (key "x")
    ⟨.data .undefined false,true,false⟩).preventExtensions}

def hooks : Cell :=
  {base := ((Ordinary.create none).put (key "getOwnPropertyDescriptor")
    ⟨.data (.number (Number.ofInt 1)) false,true,false⟩).preventExtensions}

structure Example (h : Heap) (p t u : ObjectId) : Prop where
  proxy : h.objects p = some (proxyCell t u target)
  object : h.objects t = some target
  handler : h.objects u = some hooks

variable {r initial : Realm} {h final : Heap} {t u p : ObjectId} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem installed (record : Installed r h) (found : h.objects t = some target)
    (seen : h.objects u = some hooks) (fresh : h.objects p = none) :
    let last := h.set p (proxyCell t u target)
    Runs dispatch h (construct r.proxyConstructor [.object t,.object u]) last (.ok p) ∧
    Example last p t u := by
  have nt : t ≠ p := by rintro rfl; simp [found] at fresh
  have nu : u ≠ p := by rintro rfl; simp [seen] at fresh
  exact ⟨record.construct_iff.mpr ⟨_,_,_,rfl,rfl,found,fresh,rfl⟩,
    Heap.get_set ..,(Heap.get_other _ _ _ _ nt).trans found,
    (Heap.get_other _ _ _ _ nu).trans seen⟩

theorem Example.active (a : Example h p t u) : Active h p t u := ⟨_,a.proxy,rfl,rfl⟩

theorem Example.closed (a : Example h p t u) :
    Runs dispatch h (invoke p .extensible) h (.ok false) := by
  apply (a.active.traps (k := key "isExtensible") (action := Proxy.extensible) rfl).mpr
  exact .inl ⟨h,.step (.invoke a.handler
    (body := ordinaryGet u (key "isExtensible") (.object u)) rfl
    (.step (.invoke a.handler (body := .done none) rfl .done)
      (.step (.invoke a.handler (body := .done none) rfl .done) (.done (result := .ok Value.undefined))))) .done,
    .step (.invoke a.object (body := .done false) rfl .done) .done⟩

theorem Example.keys (a : Example h p t u) :
    Runs dispatch h (invoke p .ownKeys) h (.ok [key "x"]) := by
  apply (a.active.traps (k := key "ownKeys") (action := Proxy.ownKeys) rfl).mpr
  exact .inl ⟨h,.step (.invoke a.handler
    (body := ordinaryGet u (key "ownKeys") (.object u)) rfl
    (.step (.invoke a.handler (body := .done none) rfl .done)
      (.step (.invoke a.handler (body := .done none) rfl .done) (.done (result := .ok Value.undefined))))) .done,
    .step (.invoke a.object (body := .done target.base.ownPropertyKeys) rfl .done)
      (by
        have keys : target.base.ownPropertyKeys = [key "x"] := by
          rw [Ordinary.ownPropertyKeys_of_no_index _ (by decide +kernel)]; decide +kernel
        rw [keys]; exact .done)⟩

def Locked (h : Heap) (u : ObjectId) :=
  ∃ c, h.objects u = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.base.extensible = false ∧ c.base.prototype = none ∧
    c.base.own (key "getOwnPropertyDescriptor") =
      some ⟨.data (.number (Number.ofInt 1)) false,true,false⟩

theorem Example.locked (a : Example h p t u) : Locked h u :=
  ⟨_,a.handler,rfl,rfl,rfl,rfl,rfl⟩

theorem Locked.preserved (locked : Locked h u) (step : ordinaryTransition h final) :
    Locked final u := by
  obtain ⟨c,live,tag,bare,closed,root,old⟩ := locked
  obtain ⟨c',found,fam,keep⟩ := step _ _ live (by simp [ordinary,family,tag,bare])
  have ordinary : c'.flavor = .ordinary ∧ c'.typedArray = none := by
    cases kind : c'.flavor <;> cases view : c'.typedArray <;>
      simp [family,kind,view,tag,bare] at fam ⊢
  obtain ⟨ext,proto,_⟩ := keep.closed closed
  obtain ⟨⟨fields,e,b⟩,current,ok⟩ := keep.retained _ _ old rfl
  refine ⟨_,found,ordinary.1,ordinary.2,ext,proto.trans root,?_⟩
  rw [current]
  cases fields <;> simp [Descriptor.allowed,Value.sameValue] at ok ⊢ <;> grind

theorem Locked.own (locked : Locked h u) (active : Active h p t u) (k : Key) :
    Runs dispatch h (invoke p (.own k)) final out ↔
      final = h ∧ out = .error (.fault .typeError) := by
  obtain ⟨c,live,tag,bare,_,_,prop⟩ := locked
  have read : Exact dispatch h (invoke u (.get (key "getOwnPropertyDescriptor") (.object u))) h
      (.number (Number.ofInt 1)) :=
    exact_data live (by simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody]) prop _
  rw [active.body rfl,Proxy.active,Proxy.trap]
  have err : ∀ {last ans}, Runs dispatch h
      (getMethod (current h initial) (.object u) (key "getOwnPropertyDescriptor")) last ans ↔
      last = h ∧ ans = .error (.fault .typeError) := by
    intro last ans
    simp only [getMethod,getV,toObject,Bind.bind,pure,Program.bind,Program.done]
    rw [exact_bind read]
    exact ArrayInstances.done_iff
  simp only [Bind.bind,Conventions.question_iff,err,reduceCtorEq,and_false,false_and,exists_false,
    false_or,Except.error.injEq]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,eq⟩; exact ⟨rfl,eq⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,rfl⟩

theorem Example.noObservation (a : Example h p t u) (k : Key) :
    ¬observableOwn dispatch h p k ∧ ¬Invariants.absent dispatch h p k := by
  constructor
  · rintro ⟨_,_,run⟩
    obtain ⟨_,bad⟩ := (a.locked.own a.active _).mp run
    contradiction
  · rintro ⟨⟨_,run⟩,_⟩
    obtain ⟨_,bad⟩ := (a.locked.own a.active _).mp run
    contradiction

def events (h : Heap) (p : ObjectId) : List Invocation :=
  [⟨h,h,.answer p .extensible (.ok false)⟩,⟨h,h,.answer p .ownKeys (.ok [key "x"])⟩]

theorem Example.execution (a : Example h p t u) :
    Trace initial dispatch (fun _ => False) h (events h p) h := by
  have one : realized initial dispatch ⟨h,h,.answer p .extensible (.ok false)⟩ :=
    ⟨⟨rfl,⟨_,a.proxy,rfl⟩,Runs.expose_normal _ a.closed⟩,trivial⟩
  have two : realized initial dispatch ⟨h,h,.answer p .ownKeys (.ok [key "x"])⟩ :=
    ⟨⟨rfl,⟨_,a.proxy,rfl⟩,Runs.expose_normal _ a.keys⟩,trivial⟩
  exact .cons (.inl one) (.cons (.inl two) .nil)

/-- The two normal observations pass the executable history check. It
is the additional, pointwise observability requirement that fails. -/
theorem Example.separation (a : Example h p t u) :
    check ((events h p).map Invocation.event) = true ∧
      ¬essentialInvariants initial dispatch h := by
  constructor
  · simp [check,checkFrom,events,accepts,History.accepts,History.normalOK,History.learn,
      advance,Invariants.initial,essential]
  · intro holds
    have pass := (holds _ _ a.execution).1.2.2.1.2.2
    have closed : (advance Invariants.initial (.answer p .extensible (.ok false)) p).closed = true :=
      by simp [advance,History.learn]
    have contradictionKey := (pass closed (key "x")).mp (List.mem_cons_self ..)
    exact (a.noObservation _).1 contradictionKey


/-- A finite witness for any initial realm. Only the three involved
objects are used for these two internal-method calls. The separate
installed theorem gives public construction from an installed realm. -/
def source : Heap :=
  {objects := fun i => if i = ⟨0⟩ then some target else if i = ⟨1⟩ then some hooks else none,
   envs := fun _ => none}

theorem witness (initial : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let f := source.set ⟨2⟩ (proxyCell ⟨0⟩ ⟨1⟩ target)
    Runs (ecmaDispatch initial opts host policy) source (proxyCreate (.object ⟨0⟩) (.object ⟨1⟩))
        f (.ok ⟨2⟩) ∧ Example f ⟨2⟩ ⟨0⟩ ⟨1⟩ ∧
      ¬essentialInvariants initial (ecmaDispatch initial opts host policy) f := by
  intro f
  have exampleHeap : Example f ⟨2⟩ ⟨0⟩ ⟨1⟩ := ⟨Heap.get_set ..,rfl,rfl⟩
  exact ⟨CollectionConstructors.proxy_create.mpr ⟨_,_,target,rfl,rfl,rfl,rfl,rfl⟩,
    exampleHeap,exampleHeap.separation.2⟩

end Ecma262.Runtime.ProxyAudit.Observation
