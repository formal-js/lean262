module

public import Ecma262.Runtime.PromiseHandlers.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States ReferenceRecords
open ProxyAudit (cleared revoker first_call exact_data exact_bind)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {h f : Heap} {r caller : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {o p a b g id : ObjectId}
    {c obj : Cell} {w e conf : Bool} {setter : Accessor} {k : Key}
local notation "dispatch" => ecmaDispatch caller opts host policy

theorem getter (found : h.objects o = some c) (ordinary : c.flavor = .ordinary)
    (plain : c.typedArray = none)
    (own : c.base.own k = some ⟨.accessor (some g) setter,e,conf⟩)
    (live : h.objects g = some (revoker r p)) (atP : h.objects p = some obj) (ne : g ≠ p) :
    Exact dispatch h (get o k) (cleared h g p (revoker r p) obj) .undefined := by
  intro last result
  rw [get,StringInstances.invoke_iff found (p := ordinaryGet o k (.object o)) (by
    simp [ecmaDispatch,runtimeDispatch,ordinary,plain,objectDispatch,ordinaryBody])]
  simp only [ordinaryGet,Bind.bind,exact_bind (ProxyAudit.plain_property found ordinary plain _),own]
  exact first_call live rfl (r := r) rfl rfl atP ne _ _ _ _

/-- The species getter is a live revoker. It revokes a callable proxy
which will be looked up as then, and returns undefined, selecting the
default constructor. This receiver also serves as its own constructor. -/
structure Revoking (r : Realm) (h : Heap) (o p g : ObjectId) (c obj : Cell) : Prop where
  found : h.objects o = some c
  ordinary : c.flavor = .ordinary
  plain : c.typedArray = none
  ctor : c.base.own (key "constructor") = some ⟨.data (.object o) true,true,true⟩
  species : c.base.own (.sym r.speciesSymbol) = some ⟨.accessor (some g) none,false,true⟩
  thenKey : c.base.own (key "then") = some ⟨.data (.object p) true,true,true⟩
  live : h.objects g = some (revoker r p)
  atP : h.objects p = some obj
  active : ∃ t u, obj.flavor = .proxy (some (t,u))
  untyped : obj.typedArray = none
  callable : obj.callable = true

theorem Revoking.separate (live : Revoking r h o p g c obj) : o ≠ p ∧ o ≠ g ∧ g ≠ p := by
  obtain ⟨t,u,active⟩ := live.active
  have ordinary := live.ordinary
  refine ⟨?_,?_,?_⟩
  · rintro rfl; cases live.found.symm.trans live.atP; rw [ordinary] at active; contradiction
  · rintro rfl; cases live.found.symm.trans live.live; contradiction
  · rintro rfl; cases live.atP.symm.trans live.live; contradiction

theorem Revoking.selected (live : Revoking r h o p g c obj) :
    Runs dispatch h (speciesConstructor r o r.promiseConstructor)
      (cleared h g p (revoker r p) obj) (.ok r.promiseConstructor) := by
  have first : Exact dispatch h (get o (key "constructor")) h (.object o) :=
    exact_data live.found (by
      simp [ecmaDispatch,runtimeDispatch,live.ordinary,live.plain,objectDispatch,ordinaryBody])
        live.ctor _
  exact missing_species first.run
    (getter live.found live.ordinary live.plain live.species live.live live.atP
      live.separate.2.2).run (.inl rfl)

def captured (r : Realm) (h : Heap) (p g a b : ObjectId) (obj : Cell) :=
  both (cleared h g p (revoker r p) obj) r r.promiseConstructor p a b

private theorem fresh_clear (live : Revoking r h o p g c obj) (free : h.objects a = none) :
    (cleared h g p (revoker r p) obj).objects a = none := by
  have ng : a ≠ g := by rintro rfl; rw [live.live] at free; contradiction
  have np : a ≠ p := by rintro rfl; rw [live.atP] at free; contradiction
  exact (Heap.get_other _ _ _ _ np).trans ((Heap.get_other _ _ _ _ ng).trans free)

/-- Revocation removes neither the callback's [[Call]] nor its
identity. Both closures are allocated before the call to then throws. -/
theorem Revoking.body (live : Revoking r h o p g c obj)
    (fa : h.objects a = none) (fb : h.objects b = none) (ne : a ≠ b) :
    let after := captured r h p g a b obj
    Runs dispatch h (PromiseFn.finallyDo r (.object o) (.object p)) after
      (.error (.fault .typeError)) ∧
    Handlers r after r.promiseConstructor p a b ∧
    after.objects p = some {obj with flavor := .proxy none} := by
  intro after
  let mid := cleared h g p (revoker r p) obj
  have atP : mid.objects p = some {obj with flavor := .proxy none} := Heap.get_set ..
  have atO : mid.objects o = some c := (Heap.get_other _ _ _ _ live.separate.1).trans
    ((Heap.get_other _ _ _ _ live.separate.2.1).trans live.found)
  have first := fresh_clear live fa
  have second := fresh_clear live fb
  obtain ⟨pair,keep⟩ := handlers (r := r) (fn := p) (ctor := r.promiseConstructor) first second ne
  have read : Exact dispatch after (get o (key "then")) after (.object p) :=
    exact_data (keep.1 _ _ atO) (by
      simp [ecmaDispatch,runtimeDispatch,live.ordinary,live.plain,objectDispatch,ordinaryBody])
        live.thenKey _
  have can : Has mid Cell.callable p := ⟨_,atP,live.callable⟩
  refine ⟨order.mpr (.inl ⟨_,_,live.selected,(paired can).mpr
    ⟨_,_,first,second,ne,?_⟩⟩),pair,keep.1 _ _ atP⟩
  change run _ _ _ _ _
  rw [ArrayJoin.run_invoked,ArrayJoin.invoked,objectFor,followed_success]
  refine .inl ⟨after,.object p,Conventions.method_iff.mp read.run,?_⟩
  simp only [dispatchCall]
  refine .inl ⟨after,_,⟨_,keep.1 _ _ atP,rfl,rfl⟩,?_⟩
  simp only [live.callable,ite_true]
  exact Conventions.method_iff.mp ((ProxyAudit.post_iff (keep.1 _ _ atP)
    rfl live.untyped _ rfl).mpr ⟨rfl,rfl⟩)

/-- Entering the method adds a context and nothing else, and every write in
`captured` leaves the contexts alone. Proved one write at a time. -/
private theorem restored (fn : ObjectId) (cell : Cell) :
    (captured r h p g a b obj).set id cell =
      {(captured r (WeakConstructors.enter h r fn) p g a b obj).set id cell with contexts := h.contexts} := by
  simp only [WeakConstructors.enter,captured,both,PromiseAudit.close,StandardObjects.initialized,
    ProxyAudit.cleared,Heap.set_withContexts]
  rfl

theorem Revoking.public (live : Revoking r h o p g c obj)
    (ins : Record r h) (fa : h.objects a = none) (fb : h.objects b = none) (ne : a ≠ b)
    (fresh : h.objects id = none) (na : id ≠ a) (nb : id ≠ b) (tail : List Value) :
    Runs dispatch h (publicCall r (lit "finally") (.object o) (.object p :: tail))
      ((captured r h p g a b obj).set id (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  obtain ⟨fn,_,bridge⟩ := public_finally (caller := caller) (opts := opts)
    (host := host) (policy := policy) ins (.object o) (.object p :: tail)
  let start := entered r fn h
  have inside : Revoking r start o p g c obj :=
    ⟨live.found,live.ordinary,live.plain,live.ctor,live.species,live.thenKey,
      live.live,live.atP,live.active,live.untyped,live.callable⟩
  have raw := (inside.body (caller := caller) (opts := opts) (host := host)
    (policy := policy) fa fb ne).1
  have clear : (captured r start p g a b obj).objects id = none :=
    (unchanged _ _ _ _ _ nb).trans ((unchanged _ _ _ _ _ na).trans (fresh_clear inside fresh))
  refine (bridge _ _).mpr ⟨_,_,.fault .typeError,?_,⟨id,clear,rfl,rfl⟩,restored fn _⟩
  rw [←finally_body]
  exact raw

end Ecma262.Runtime.PromiseHandlers
