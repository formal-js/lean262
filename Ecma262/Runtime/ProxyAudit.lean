module

public import Ecma262.Runtime.ProxyAudit.FromRealm
public import Ecma262.Runtime.ProxyAudit.History
public import Ecma262.Runtime.ProxyAudit.Descriptors
public import Ecma262.Runtime.ProxyAudit.Keys

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open TemplateAudit (Exact)
open CollectionConstructors (proxyCell)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {h post : Heap} {c a : Cell} {t u p f o : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Making a proxy is allowed even when the target or handler is itself
a revoked proxy. Only the target's method flags are used. -/
theorem Installed.construct (record : Installed r h) (target : h.objects t = some c)
    (handler : h.objects u = some a) (free : h.objects p = none)
    (nt : Option ObjectId) (rest : List Value) :
    let created := h.set p (proxyCell t u c)
    Runs dispatch h (Runtime.construct r.proxyConstructor (.object t :: .object u :: rest) nt)
      created (.ok p) ∧
    Invariants.activeProxy created (proxyCell t u c) ∧
    Invariants.MethodTable initial opts dispatch created p (proxyCell t u c) (fun _ => False) ∧
    Active created p t u := by
  intro created
  have nt : t ≠ p := by rintro rfl; simp [target] at free
  have nu : u ≠ p := by rintro rfl; simp [handler] at free
  have seen : created.objects p = some (proxyCell t u c) := Heap.get_set ..
  exact ⟨record.construct_iff.mpr ⟨_,_,_,rfl,rfl,target,free,rfl⟩,
    Invariants.new_proxy _ _ _ _ _ ((Heap.get_other _ _ _ _ nt).trans target)
      ((Heap.get_other _ _ _ _ nu).trans handler),
    proxy_table seen (slot := some (t,u)) rfl rfl (fun ok => (Bool.and_eq_true_iff.mp ok).1),
    ⟨_,seen,rfl,rfl⟩⟩

def revoked (h : Heap) (r : Realm) (t u : ObjectId) (c : Cell) (p f o : ObjectId) :=
  cleared (result h r t u c p f o) f p (revoker r p) (proxyCell t u c)

/-- Proxy.revocable, both reads on its result, the first invocation and
all further invocations. The pair retains both identities. Revocation
preserves method support and every unrelated object, and all subsequent
essential internal-method calls throw before consulting the handler. -/
theorem Installed.lifecycle (record : Installed r h)
    (target : h.objects t = some c) (handler : h.objects u = some a) (fresh : Fresh h p f o)
    (rest : List Value) :
    let before := result h r t u c p f o
    let after := revoked h r t u c p f o
    let d := dispatch
    Runs d h (invokeValue r (.object r.proxyConstructor) (key "revocable")
        (.object t :: .object u :: rest)) before (.ok (.object o)) ∧
    Invariants.activeProxy before (proxyCell t u c) ∧
    Exact d before (get o (key "proxy")) before (.object p) ∧
    Exact d before (get o (key "revoke")) before (.object f) ∧
    (∀ recv args, Exact d before (call (.object f) recv args) after .undefined) ∧
    (∀ recv args, Exact d after (call (.object f) recv args) after .undefined) ∧
    Exact d after (get o (key "proxy")) after (.object p) ∧
    Exact d after (get o (key "revoke")) after (.object f) ∧
    Runs d after (isCallable (.object p)) after (.ok c.callable) ∧
    Runs d after (isConstructor (.object p)) after (.ok (c.callable && c.constructor)) ∧
    Invariants.ordinaryTransition before after ∧
    Invariants.exoticTransition (fun x => x = p) before after ∧
    ∀ {α} (m : Method α), Invariants.essential m = true → ∀ last out,
      Runs d after (invoke p m) last out ↔ last = after ∧ out = .error (.fault .typeError) := by
  intro before after d
  obtain ⟨proxy,fn,object⟩ := fresh.found r t u c
  obtain ⟨newProxy,newFn,_,frame⟩ := after_clear before (revoker r p) (proxyCell t u c)
    fresh.fp (t := t) (u := u) rfl
  obtain ⟨readP,readF⟩ :=
    read_pair (initial := initial) (opts := opts) (host := host) (policy := policy) object
  have stays := (frame o fresh.ofn fresh.op).trans object
  obtain ⟨laterP,laterF⟩ :=
    read_pair (initial := initial) (opts := opts) (host := host) (policy := policy) stays
  have trans := clear_transitions fn rfl proxy (t := t) (u := u) rfl fresh.fp (fun x => x = p) rfl
  exact ⟨record.revocable_iff.mpr ⟨_,_,_,_,_,_,rfl,rfl,target,fresh,rfl,rfl⟩,
    (fresh.active r target handler).2,readP,readF,
    first_call fn rfl (r := r) rfl rfl proxy fresh.fp,
    repeated newFn rfl (r := r) rfl rfl,laterP,laterF,
    .step (.read newProxy) .done,.step (.read newProxy) .done,trans.1,trans.2,
    fun m essential _ _ => post_iff newProxy rfl rfl m essential⟩

end Ecma262.Runtime.ProxyAudit
