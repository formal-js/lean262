module

public import Ecma262.Runtime.BooleanAudit.Frame
public import Ecma262.Runtime.ProxyAudit.Frame

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BooleanAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r initial : Realm} {h mid final : Heap} {o p fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {b : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

open CollectionConstructors (proxyCell)
open ProxyAudit (Fresh result revoker cleared first_call)
variable {other : Realm} {t u f err' : ObjectId} {target handler : Cell}

private theorem kept {c d : Cell} (vacant : h.objects o = none) (live : h.objects p = some c) :
    (h.set o d).objects p = some c := by
  have ne : p ≠ o := by rintro rfl; rw [live] at vacant; contradiction
  rw [Heap.get_other _ _ _ _ ne,live]

/-- Wrapping even a branded target cannot transfer [[BooleanData]].
This is one continuous sequence, including error allocation and a real
revoker call between the two attempted Boolean method calls. The
constructor of the Proxy and the borrowed methods can be from different
realms. Neither operation enters the handler or revisits the target. -/
theorem proxy_sequence (ins : Installed r h) (proxies : ProxyAudit.Installed other h)
    (found : h.objects t = some target) (brand : target.primitive = some (.boolean b))
    (hooks : h.objects u = some handler) (free : Fresh h p f o)
    (first : (result h other t u target p f o).objects err = none)
    (second : (withError r (result h other t u target p f o) err).objects err' = none)
    (op next : Op) :
    let before := result h other t u target p f o
    let throwing := withError r before err
    let after := cleared throwing f p (revoker other p) (proxyCell t u target)
    Runs dispatch h (invokeValue other (.object other.proxyConstructor) (key "revocable")
      [.object t,.object u]) before (.ok (.object o)) ∧
    Invariants.activeProxy before (proxyCell t u target) ∧
    Runs dispatch before (publicCall r op (.object t) args) before (.ok (op.result b)) ∧
    Runs dispatch before (publicCall r op (.object p) args) throwing
      (.error (.thrown (.object err))) ∧
    Runs dispatch throwing (call (.object f) .undefined []) after (.ok .undefined) ∧
    after.objects p = some {proxyCell t u target with flavor := .proxy none} ∧
    Runs dispatch after (publicCall r next (.object p) args) (withError r after err')
      (.error (.thrown (.object err'))) := by
  intro before throwing after
  obtain ⟨live,fn,_⟩ := free.found other t u target
  have methods : Installed r before := ins.preserved (fun old => free.frame _ _ _ _ old)
  have thrownP : throwing.objects p = some (proxyCell t u target) := kept first live
  have thrownF : throwing.objects f = some (revoker other p) := kept first fn
  have clearedP : after.objects p = some {proxyCell t u target with flavor := .proxy none} :=
    Heap.get_set ..
  have frame (j) (nf : j ≠ f) (np : j ≠ p) : after.objects j = throwing.objects j :=
    (Heap.get_other _ _ _ _ np).trans (Heap.get_other _ _ _ _ nf)
  have later : Installed r after := by
    apply ins.preserved
    intro j c old
    have ne (id) (vacant : h.objects id = none) : j ≠ id := by
      rintro rfl
      rw [old] at vacant
      contradiction
    rw [frame j (ne _ free.fn) (ne _ free.proxy)]
    exact kept first (free.frame _ _ _ _ old)
  have unused : after.objects err' = none := by
    have nf : err' ≠ f := by rintro rfl; exact absurd (second.symm.trans thrownF) (by simp)
    have np : err' ≠ p := by rintro rfl; exact absurd (second.symm.trans thrownP) (by simp)
    exact (frame err' nf np).trans second
  exact ⟨proxies.revocable_iff.mpr ⟨_,_,_,_,_,_,rfl,rfl,found,free,rfl,rfl⟩,
    (free.active other found hooks).2,
    success methods (branded (free.frame _ _ _ _ found) brand),
    rejection methods (object live) first,
    (first_call thrownF rfl (r := other) rfl rfl thrownP free.fp _ _).run,clearedP,
    rejection later (object clearedP) unused⟩

end Ecma262.Runtime.BooleanAudit
