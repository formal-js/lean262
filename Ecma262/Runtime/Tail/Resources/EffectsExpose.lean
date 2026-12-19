module

public import Ecma262.Runtime.Tail.Resources.EffectsCalls
public import Ecma262.Runtime.FunctionPrototype.Public

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources
open CollectionAbrupt (expose_error Published)
open BufferConstructors (exposed_ok)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {p : Program α} {δ : Dispatch} {r : Realm} {h f : Heap} {out : Outcome α}

/-- Materializing a fault may allocate a fresh error in the callee's realm.
Replay picks the very same identity in the same post-effect object store. -/
theorem Stable.expose (ok : Stable p) (r : Realm) : Stable (exposeThrow r p) := by
  intro δ h final result t agree work
  cases result with
  | ok =>
    obtain ⟨eq,run⟩ := ok agree (exposed_ok.mp work)
    exact ⟨eq,exposed_ok.mpr run⟩
  | error e =>
    obtain ⟨m,raw,steps,pub⟩ := expose_error.mp work
    obtain ⟨eq,back⟩ := ok agree steps
    cases raw with
    | fault err =>
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨eq,expose_error.mpr ⟨_,_,back,id,free,rfl,rfl⟩⟩
    | _ =>
      obtain ⟨rfl,rfl⟩ := pub
      exact ⟨eq,expose_error.mpr ⟨_,_,back,rfl,rfl⟩⟩

namespace Effects

def PublishedResult (out : Outcome α) : Prop :=
  ∀ e, out ≠ .error (.fault e)

theorem exposed (work : Runs δ h (exposeThrow r p) f out) : PublishedResult out := by
  intro err bad
  cases bad
  obtain ⟨m,raw,_,pub⟩ := expose_error.mp work
  cases raw <;> simp [Published] at pub

/-- Once an inner built-in has exposed an exception, an enclosing
Function.prototype.call neither allocates again nor changes its realm. -/
theorem expose_iff (ok : ∀ {f out}, Runs δ h p f out → PublishedResult out) :
    Runs δ h (exposeThrow r p) f out ↔ Runs δ h p f out := by
  cases out with
  | ok => exact exposed_ok
  | error e =>
    rw [expose_error]
    constructor
    · rintro ⟨m,raw,work,pub⟩
      cases raw with
      | fault err => exact absurd rfl (ok work err)
      | _ => obtain ⟨rfl,rfl⟩ := pub; exact work
    · intro work
      cases e with
      | fault err => exact absurd rfl (ok work err)
      | _ => exact ⟨_,_,work,rfl,rfl⟩

end Effects
end Ecma262.Runtime.Tail.Resources
