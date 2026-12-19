module

public import Ecma262.Runtime.HostLayer.Exotic.Restrictions
public import Ecma262.Runtime.HostLayer.Exotic.ReadOnly

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Exotic
open Invariants

variable {α : Type} {δ : Dispatch} {h final : Heap} {o : ObjectId} {c : Cell}
    {m : Method α} {body : Program α}

/-- Unsupported uses still require an implementation. The TypeError
need not occur before all effects. Every completion admitted by the
host boundary has to be the TypeError, not just one possible result. -/
theorem Routed.unsupported_iff (route : Routed δ)
    (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    (valid : c.constructor = true → c.callable = true)
    (has : hasMethod c m = true) (custom : ordinaryGet δ.host o m = false)
    (code : δ.host.methods h.contexts o c m = some body) :
    unsupportedExoticUse δ h o m ↔
      (∃ finish, Runs δ h body finish (.error (.fault .typeError))) ∧
      ∀ finish out, Runs δ h body finish out → Host.normalOrThrow out = true →
        out = .error (.fault .typeError) := by
  have run (f : Heap) (out : Outcome α) :
      Runs δ h (invoke o m) f out ↔ Runs δ h body f out ∧ Host.normalOrThrow out = true := by
    rw [route.delegated live kind valid has custom,code]
    simp
  constructor
  · rintro ⟨_,_,_,⟨f,attempt⟩,all⟩
    exact ⟨⟨f,((run _ _).mp attempt).1⟩,fun finish out raw ok =>
      all finish out ((run _ _).mpr ⟨raw,ok⟩)⟩
  · rintro ⟨⟨f,raw⟩,all⟩
    refine ⟨c,live,(host_exotic (m := m) kind).2.1,⟨f,(run _ _).mpr ⟨raw,rfl⟩⟩,?_⟩
    intro finish out attempt
    exact (run _ _).mp attempt |>.elim (all finish out)

theorem unsupported_throw (bad : unsupportedExoticUse δ h o m) (r : Realm)
    (fresh : ∀ finish, Runs δ h (invoke o m) finish (.error (.fault .typeError)) →
      ∃ obj, finish.objects obj = none) :
    ∃ finish obj, Runs δ h (invoke o m) finish (.error (.fault .typeError)) ∧
      Runs δ h (exposeThrow r (invoke o m))
        (finish.set obj (errorCell (r.errorProto (.native .typeError))))
        (.error (.thrown (.object obj))) := by
  obtain ⟨_,_,_,⟨finish,run⟩,_⟩ := bad
  obtain ⟨obj,slot⟩ := fresh finish run
  exact ⟨finish,obj,run,run.expose_fault r slot⟩

end Ecma262.Runtime.HostLayer.Exotic
