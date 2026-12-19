module

public import Ecma262.Runtime.InvariantAudit.Inherited
public import Ecma262.Runtime.InvariantAudit.Accessor
public import Ecma262.Runtime.CollectionAbruptBase

@[expose] public section

namespace Ecma262.Runtime.CallableAudit
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

/-- OrdinaryGet on a path ending at an accessor. All path checks
are in the original heap. A successful lookup reads no descriptor
after calling the getter, even when the callback removes the property. -/
theorem get {out : Outcome Value} (path : Path δ h k i (some ⟨.accessor g s,e,b⟩)) :
    Runs δ h (invoke i (.get k recv)) f out ↔ Runs δ h (Accessors.readAction g recv) f out := by
  generalize eq : some (Property.mk (.accessor g s) e b) = result at path
  induction path with
  | hit here own =>
    cases eq
    rw [StringInstances.invoke_iff here.live (p := ordinaryGet _ _ _)
      (here.methods (.get k recv) True.intro)]
    simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind (here.own k),own]
    cases g <;> rfl
  | stop => contradiction
  | next here own parent _ ih =>
    rw [StringInstances.invoke_iff here.live (p := ordinaryGet _ _ _)
      (here.methods (.get k recv) True.intro)]
    simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind (here.own k),own,
      ProxyAudit.exact_bind here.parent,parent]
    exact ih eq

/-- OrdinarySetWithOwnDescriptor through any finite path of ordinary
property methods. The receiver is forwarded unchanged, including a
primitive receiver, and the sole argument is the assigned value. -/
theorem set {out : Outcome Bool} (path : Path δ h k i (some ⟨.accessor g s,e,b⟩)) :
    Runs δ h (invoke i (.set k v recv)) f out ↔ Runs δ h (Accessors.writeAction s recv v) f out := by
  generalize eq : some (Property.mk (.accessor g s) e b) = result at path
  induction path with
  | hit here own =>
    cases eq
    rw [StringInstances.invoke_iff here.live (p := ordinarySet _ _ _ _)
      (here.methods (.set k v recv) True.intro)]
    simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (here.own k),own]
    cases s <;> rfl
  | stop => contradiction
  | next here own parent _ ih =>
    rw [StringInstances.invoke_iff here.live (p := ordinarySet _ _ _ _)
      (here.methods (.set k v recv) True.intro)]
    simp only [ordinarySet,Bind.bind,ProxyAudit.exact_bind (here.own k),own,
      ordinarySetWithOwnDescriptor,Option.isNone_none,↓reduceIte,ProxyAudit.exact_bind here.parent,parent]
    exact ih eq

/-- Calling a known callable does one guarded lookup before normal
dispatch. The lookup contributes no observable state change. -/
theorem call_invoke {args : List Value} {out : Outcome Value}
    (live : callable h (some fn)) :
    Runs δ h (call (.object fn) recv args) f out ↔
      Runs δ h (invoke fn (.call recv args)) f out := by
  obtain ⟨u,found,yes⟩ := live _ rfl
  have fetch : Exact δ h (Runtime.read fn) h u := by
    intro last result
    change ReferenceRecords.run δ (Runtime.read fn) h last result ↔ _
    rw [ReferenceRecords.run_read]
    simp [ReferenceRecords.objectSlot,found]
  unfold call
  simp only [Bind.bind,ProxyAudit.exact_bind fetch,yes]
  rfl

/-- Discard only the normal result of a setter. -/
def reply : Outcome Value → Outcome Bool
  | .ok _ => .ok true
  | .error e => .error e

theorem getter {out : Outcome Value}
    (path : Path δ h k i (some ⟨.accessor (some fn) s,e,b⟩))
    (live : callable h (some fn)) :
    Runs δ h (invoke i (.get k recv)) f out ↔
      Runs δ h (invoke fn (.call recv [])) f out :=
  (get path).trans (call_invoke live)

theorem setter {out : Outcome Bool}
    (path : Path δ h k i (some ⟨.accessor g (some fn),e,b⟩))
    (live : callable h (some fn)) :
    Runs δ h (invoke i (.set k v recv)) f out ↔
      ∃ result, Runs δ h (invoke fn (.call recv [v])) f result ∧ out = reply result := by
  rw [set path]
  change Runs δ h (Program.bind (call (.object fn) recv [v]) (fun _ => .done true)) f out ↔ _
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,x,called,done⟩|⟨err,called,rfl⟩)
    · cases done; exact ⟨_,(call_invoke live).mp called,rfl⟩
    exact ⟨_,(call_invoke live).mp called,rfl⟩
  rintro ⟨_|_,called,rfl⟩
  · exact .inr ⟨_,(call_invoke live).mpr called,rfl⟩
  exact .inl ⟨_,_,(call_invoke live).mpr called,.done⟩

theorem getter_exposed {out : Outcome Value}
    (path : Path δ h k i (some ⟨.accessor (some fn) s,e,b⟩))
    (live : callable h (some fn)) :
    Runs δ h (exposeThrow r (invoke i (.get k recv))) f out ↔
      Runs δ h (exposeThrow r (invoke fn (.call recv []))) f out := by
  cases out with
  | ok => rw [BufferConstructors.exposed_ok,BufferConstructors.exposed_ok,getter path live]
  | error =>
    simp only [CollectionAbrupt.expose_error,getter path live]

theorem setter_exposed {out : Outcome Bool}
    (path : Path δ h k i (some ⟨.accessor g (some fn),e,b⟩))
    (live : callable h (some fn)) :
    Runs δ h (exposeThrow r (invoke i (.set k v recv))) f out ↔
      ∃ result, Runs δ h (exposeThrow r (invoke fn (.call recv [v]))) f result ∧
        out = reply result := by
  constructor
  · intro ran
    cases out with
    | ok =>
      obtain ⟨result,call,eq⟩ := (setter path live).mp (BufferConstructors.exposed_ok.mp ran)
      cases result with
      | ok => exact ⟨_,Runs.expose_normal r call,eq⟩
      | error => contradiction
    | error err =>
      obtain ⟨m,raw,run,published⟩ := CollectionAbrupt.expose_error.mp ran
      obtain ⟨result,call,eq⟩ := (setter path live).mp run
      cases result with
      | ok => contradiction
      | error e =>
        cases eq
        exact ⟨.error err,CollectionAbrupt.expose_error.mpr ⟨_,_,call,published⟩,rfl⟩
  rintro ⟨result,call,rfl⟩
  cases result with
  | ok =>
    exact Runs.expose_normal _ ((setter path live).mpr ⟨_,BufferConstructors.exposed_ok.mp call,rfl⟩)
  | error =>
    obtain ⟨m,raw,called,published⟩ := CollectionAbrupt.expose_error.mp call
    exact CollectionAbrupt.expose_error.mpr ⟨m,raw,(setter path live).mpr ⟨_,called,rfl⟩,published⟩

end Ecma262.Runtime.CallableAudit
