module

public import Ecma262.Runtime.HostLayer.Boundary
public import Ecma262.Runtime.Private
public import Ecma262.Runtime.EnvironmentRecords.Effects

@[expose] public section

namespace Ecma262.Runtime.HostLayer
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {h f : Heap} {result : Outcome Unit} {obj : ObjectId}
    {c : Cell} {req : Compilation}

def Authorization (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .hostEnsure id, out =>
    Runs δ h (δ.host.ensure id) f out ∧ out.isOk = δ.host.allows id ∧ Host.normalOrThrow out = true
  | _, .ensureCompile request, out =>
    Runs δ h (δ.host.ensureCompile request) f out ∧ Host.normalOrThrow out = true
  | _, _, _ => True

theorem authorized {α : Type} {cmd : Command α} {out : Outcome α}
    (step : Executes δ h cmd f out) : Authorization δ h f cmd out := by
  cases step <;> try exact True.intro
  case ensureCompile => exact ⟨by assumption,by assumption⟩
  case hostEnsure => exact ⟨by assumption,by assumption,by assumption⟩

theorem compile_iff :
    Runs δ h (Program.issue (.ensureCompile req)) f result ↔
    Runs δ h (δ.host.ensureCompile req) f result ∧ Host.normalOrThrow result = true := by
  rw [issue_iff]
  exact ⟨authorized,fun ⟨r,v⟩ => .ensureCompile r v⟩

theorem private_iff (live : h.objects obj = some c) :
    Runs δ h (hostEnsureCanAddPrivateElement obj) f result ↔
      match c.flavor with
      | .hostExotic =>
        Runs δ h (δ.host.ensure obj) f result ∧ result.isOk = δ.host.allows obj ∧
          Host.normalOrThrow result = true
      | _ => f = h ∧ result = .ok () := by
  have start : ∀ k : Cell → Program Unit, Runs δ h (Program.bind (read obj) k) f result ↔
      Runs δ h (k c) f result := by
    intro k
    constructor
    · intro run
      cases run with
      | step cmd tail =>
        obtain ⟨_,seen,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
        cases Option.some.inj (seen.symm.trans live)
        exact tail
    · exact fun run => .step (.read live) run
  unfold hostEnsureCanAddPrivateElement
  rw [show Bind.bind = @Program.bind Cell Unit from rfl,start]
  cases c.flavor
  all_goals first
    | exact (issue_iff.trans ⟨authorized,fun ⟨r,s,v⟩ => .hostEnsure r s v⟩)
    | constructor
      · intro run; cases run; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; exact .done

theorem compile_normalOrThrow (run : Runs δ h (Program.issue (.ensureCompile req)) f result) :
    Host.normalOrThrow result = true := (compile_iff.mp run).2

theorem private_normalOrThrow (run : Runs δ h (hostEnsureCanAddPrivateElement obj) f result) :
    Host.normalOrThrow result = true := by
  have live : ∃ cell, h.objects obj = some cell := by
    cases run with
    | step cmd tail =>
      obtain ⟨_,seen,_⟩ := EnvironmentRecords.evidence cmd
      exact ⟨_,seen⟩
  obtain ⟨cell,seen⟩ := live
  have h := (private_iff seen).mp run
  split at h
  · exact h.2.2
  · rw [h.2]; rfl

theorem ordinary (live : h.objects obj = some c) (normal : c.flavor ≠ .hostExotic) :
    Runs δ h (hostEnsureCanAddPrivateElement obj) f result ↔ f = h ∧ result = .ok () := by
  rw [private_iff live]
  split <;> first | contradiction | rfl

theorem policy (live : h.objects obj = some c) (exotic : c.flavor = .hostExotic)
    (run : Runs δ h (hostEnsureCanAddPrivateElement obj) f result) :
    result.isOk = δ.host.allows obj := by
  have answer := (private_iff live).mp run
  rw [exotic] at answer
  exact answer.2.1

/-- The result's kind is fixed per identity, even when the hook
accesses different heaps and throws different values. -/
theorem stable {h' f' : Heap} {c' : Cell} {other : Outcome Unit}
    (live : h.objects obj = some c) (live' : h'.objects obj = some c')
    (same : c.flavor = .hostExotic ↔ c'.flavor = .hostExotic)
    (a : Runs δ h (hostEnsureCanAddPrivateElement obj) f result)
    (b : Runs δ h' (hostEnsureCanAddPrivateElement obj) f' other) : result.isOk = other.isOk := by
  by_cases e : c.flavor = .hostExotic
  · exact (policy live e a).trans (policy live' (same.mp e) b).symm
  · rw [((ordinary live e).mp a).2,((ordinary live' (mt same.mpr e)).mp b).2]

theorem default_compile (defaultHook : δ.host.ensureCompile req = .done ()) :
    Runs δ h (Program.issue (.ensureCompile req)) f result ↔ f = h ∧ result = .ok () := by
  rw [compile_iff,defaultHook]
  constructor
  · rintro ⟨run,_⟩; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨.done,rfl⟩

theorem default_private (live : h.objects obj = some c) (accept : δ.host.allows obj = true)
    (defaultHook : δ.host.ensure obj = .done ()) :
    Runs δ h (hostEnsureCanAddPrivateElement obj) f result ↔ f = h ∧ result = .ok () := by
  rw [private_iff live]
  split
  · rw [defaultHook,accept]
    constructor
    · rintro ⟨run,_⟩; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨.done,rfl,rfl⟩
  · rfl

end Ecma262.Runtime.HostLayer
