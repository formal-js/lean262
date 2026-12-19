import Checks.Constructors
import Ecma262.Runtime.ObjectInheritance.Immutable

namespace Checks.ObjectInheritance
open Ecma262 Runtime RealmLayout RealmStages Invariants
open Runtime.ObjectInheritance
open Runtime.ObjectPublic (Installed publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {h f : Heap} {o loopId : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

def pointing (p : ObjectId) : Cell := {base := Ordinary.create (some p)}

private theorem no_scan (live : h.objects loopId = some (pointing loopId)) (ne : loopId ≠ o)
    (step : Scan host h o parent b) : parent ≠ some loopId := by
  induction step with
  | root => nofun
  | hit _ => exact fun e => ne (Option.some.inj e.symm)
  | boundary seen _ stop =>
    rintro eq
    cases eq
    cases seen.symm.trans live
    exact stop rfl
  | more seen _ _ _ ih =>
    rintro eq
    cases eq
    cases seen.symm.trans live
    exact ih rfl

/-- On a deliberately cyclic input heap a search can still finish
immediately at the target. An unbounded search around a different
self-loop has no finite result. No reachability assertion is needed. -/
theorem cyclic (ins : Installed r h) (live : h.objects loopId = some (pointing loopId))
    (other : h.objects o = some (pointing r.objectProto))
    (ne : loopId ≠ o) (different : loopId ≠ r.objectProto) :
    (∀ f out, ¬Runs dispatch h (publicCall r (.ctor .setPrototypeOf) .undefined
      [.object o,.object loopId]) f out) ∧
    (∀ f out, Runs dispatch h (publicCall r (.ctor .setPrototypeOf) .undefined
      [.object loopId,.object loopId]) f out ↔ f = h ∧ out = .ok (.object loopId)) ∧
    (∀ f out, Runs dispatch h (Invariants.Prototypes.search loopId (some loopId)) f out ↔
      f = h ∧ out = .ok true) := by
  have impossible {m b} (step : Choice host h o (pointing r.objectProto) (some loopId) m b) :
      False := by
    cases step with
    | unchanged same => exact different (Option.some.inj same.symm)
    | locked _ closed => contradiction
    | cycle _ _ hit => exact no_scan live ne hit rfl
    | accept _ _ clear => exact no_scan live ne clear rfl
  refine ⟨?_,?_,fun _ _ => (Scan.hit live).realize⟩
  · intro f out steps
    have res := (public_ordinary (p := some loopId) ins other rfl rfl).mp steps
    cases out <;> exact impossible res.1
  · intro f out
    change Runs dispatch h (publicCall r (.ctor .setPrototypeOf) .undefined
      [.object loopId,protoValue (some loopId)]) f out ↔ _
    rw [public_ordinary ins live rfl rfl]
    constructor
    · intro result
      cases out with
      | ok v =>
        obtain ⟨choice,rfl⟩ := result
        cases choice with
        | unchanged => exact ⟨rfl,rfl⟩
        | accept diff => exact False.elim (diff rfl)
      | error err =>
        have no {m} (bad : Choice host h loopId (pointing loopId) (some loopId) m false) :
            False := by
          cases bad with
          | locked diff | cycle diff => exact diff rfl
        exact False.elim (no result.1)
    · rintro ⟨rfl,rfl⟩
      exact ⟨.unchanged rfl,rfl⟩

/-- Real installed methods after bootstrapping and one fresh ordinary
allocation. The proposed new parent equals the object being modified. -/
theorem startup (p : Policies) :
    let r := realm p
    let δ := stageDispatch r
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
    let o : ObjectId := ⟨b.next⟩
    let err : ObjectId := ⟨b.next+1⟩
    let h := b.heap.set o (pointing r.objectProto)
    Runs δ b.heap (ordinaryObjectCreate (some r.objectProto)) h (.ok o) ∧
    Runs δ h (publicCall r (.ctor .is) .undefined [.number .zero,.number .negZero]) h
      (.ok (.boolean false)) ∧
    Runs δ h (publicCall r (.ctor .is) .undefined [.number .nan,.number .nan]) h
      (.ok (.boolean true)) ∧
    Runs δ h (publicCall r (.ctor .setPrototypeOf) .undefined [.object o,.object o])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) ∧
    Runs δ h (publicCall r (.ctor .setPrototypeOf) .undefined [.object o,.null])
      (updated h o (pointing r.objectProto) none) (.ok (.object o)) := by
  intro r δ
  obtain ⟨a,b,boot,ins,_⟩ := Constructors.methods p
  refine ⟨a,b,boot,?_⟩
  intro o err h
  have space := boot.free o (Nat.le_refl _)
  have live : h.objects o = some (pointing r.objectProto) := Heap.get_set ..
  have ready : Installed r h := ins.fresh space _
  obtain ⟨_,proto,_⟩ := ins.prototype
  have diff : some r.objectProto ≠ some o := by
    intro e
    have eq := Option.some.inj e
    rw [eq] at proto
    rw [proto] at space
    contradiction
  have next : h.objects err = none :=
    (Heap.get_other _ _ _ _ (by simp [err,o])).trans (boot.free err (by simp [err]))
  refine ⟨.step (.alloc space) .done,same ready |>.mpr ⟨rfl,rfl⟩,
    same ready |>.mpr ⟨rfl,rfl⟩,?_,?_⟩
  · apply (public_ordinary (p := some o) ready live rfl rfl).mpr
    exact ⟨.cycle diff rfl (.hit live),err,next,rfl,rfl⟩
  · apply (public_ordinary (p := none) ready live rfl rfl).mpr
    exact ⟨.accept (by simp [pointing,Ordinary.create]) rfl .root,rfl⟩

end Checks.ObjectInheritance
