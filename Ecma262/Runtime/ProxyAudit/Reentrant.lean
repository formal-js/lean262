module

public import Ecma262.Runtime.ProxyAudit.Routing

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {c obj fn : Cell}
    {f o t u p : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {args : List Value} {recv : Value} {slot : Option ObjectId}
    {m : Method α} {k : Key} {action : Proxy.Trap → Program α}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem plain_property (found : h.objects u = some c) (tag : c.flavor = .ordinary)
    (bare : c.typedArray = none) (k : Key) :
    Exact dispatch h (invoke u (.own k)) h (c.base.own k) := by
  intro last out
  rw [StringInstances.invoke_iff found (p := .done (c.base.own k)) (by
    simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody])]
  exact ArrayInstances.done_iff

theorem plain_method {w e b : Bool} (found : h.objects u = some c) (tag : c.flavor = .ordinary)
    (bare : c.typedArray = none) (prop : c.base.own k = some ⟨.data (.object f) w,e,b⟩)
    (live : h.objects f = some fn) (callable : fn.callable = true) (r : Realm) :
    Exact dispatch h (getMethod r (.object u) k) h (some f) := by
  have get : Exact dispatch h (invoke u (.get k (.object u))) h (.object f) :=
    exact_data found (by simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody])
      prop _
  intro last out
  simp only [getMethod,getV,toObject,Bind.bind,pure,Program.bind,Program.done]
  rw [exact_bind get]
  simp only [CollectionKeys.Methods.read_at live,callable,ite_true]
  exact ArrayInstances.done_iff

/-- A revoker can itself be the getter for the requested trap.
The getter returns undefined, so this invocation forwards to the
previously saved target on the *already revoked* heap. -/
theorem during_lookup {e b : Bool} {setter : Accessor}
    (present : h.objects p = some obj) (active : obj.flavor = .proxy (some (t,u)))
    (plain : obj.typedArray = none) (found : h.objects u = some c)
    (tag : c.flavor = .ordinary) (bare : c.typedArray = none)
    (row : table m = some (k,action))
    (getter : c.base.own k = some ⟨.accessor (some f) setter,e,b⟩)
    (live : h.objects f = some (revoker r p)) (ne : f ≠ p) :
    Runs dispatch h (invoke p m) final out ↔
      Runs dispatch (cleared h f p (revoker r p) obj) (invoke t m) final out := by
  have step : Exact dispatch h (get u k) (cleared h f p (revoker r p) obj) .undefined := by
    intro last ans
    rw [get,StringInstances.invoke_iff found (p := ordinaryGet u k (.object u)) (by
      simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,ordinaryBody])]
    simp only [ordinaryGet,Bind.bind,exact_bind (plain_property found tag bare k),getter]
    exact first_call live rfl (r := r) rfl rfl present ne _ _ _ _
  apply Active.fallback ⟨_,present,active,plain⟩ row
  intro last ans
  simp only [getMethod,getV,toObject,Bind.bind,pure,Program.bind,Program.done]
  exact (exact_bind step).trans ArrayInstances.done_iff

/-- A different ordering arises when the revoker *is* the get trap.
Revocation completes and stays visible even when the subsequent target
descriptor comparison throws for a frozen, non-undefined value. -/
theorem during_get {w e b enum : Bool} {target : Cell} {v : Value}
    (present : h.objects p = some obj) (active : obj.flavor = .proxy (some (t,u)))
    (plain : obj.typedArray = none) (found : h.objects u = some c)
    (tag : c.flavor = .ordinary) (bare : c.typedArray = none)
    (hook : c.base.own (key "get") = some ⟨.data (.object f) w,e,b⟩)
    (live : h.objects f = some (revoker r p)) (ne : f ≠ p)
    (saved : h.objects t = some target) (ordinary : target.flavor = .ordinary)
    (untyped : target.typedArray = none)
    (frozen : target.base.own k = some ⟨.data v false,enum,false⟩) (diff : v ≠ .undefined)
    (recv : Value) :
    Runs dispatch h (invoke p (.get k recv)) final out ↔
      final = cleared h f p (revoker r p) obj ∧ out = .error (.fault .typeError) := by
  have ok : Active h p t u := ⟨_,present,active,plain⟩
  have chosen := plain_method (initial := initial) (opts := opts) (host := host)
    (policy := policy) found tag bare hook live rfl (current h initial)
  have fired : Exact dispatch h
      ((Proxy.Trap.mk (current h initial) t u f).run [keyValue k,recv])
      (cleared h f p (revoker r p) obj) .undefined :=
    first_call live rfl (r := r) rfl rfl present ne _ _
  have atTarget : (cleared h f p (revoker r p) obj).objects t = some target := by
    have nf : t ≠ f := by
      rintro rfl
      cases Option.some.inj (live.symm.trans saved)
      contradiction
    have np : t ≠ p := by
      rintro rfl
      cases Option.some.inj (present.symm.trans saved)
      rw [active] at ordinary
      contradiction
    rw [cleared,Heap.get_other _ _ _ _ np,Heap.get_other _ _ _ _ nf,saved]
  rw [ok.chosen (action := Proxy.get k recv) rfl chosen]
  have no : Proxy.validGet .undefined (some ⟨.data v false,enum,false⟩) = false := by
    simp [Proxy.validGet,Value.sameValue,Ne.symm diff]
  simp only [Proxy.get,Bind.bind,exact_bind fired,
    exact_bind (plain_property atTarget ordinary untyped k),frozen,no]
  exact ArrayInstances.done_iff

end Ecma262.Runtime.ProxyAudit
