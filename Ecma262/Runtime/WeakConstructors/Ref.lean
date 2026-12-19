module

public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.ArrayInstances.Execution
public import Ecma262.Runtime.Instances
public import Ecma262.Runtime.WeakModel

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WeakModel

theorem standard_compatible {initial : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {xs : WeakProcessing.Targets} :
    Compatible (ecmaDispatch initial opts host policy) xs := by
  intro _ bad
  contradiction

end Ecma262.Runtime.WeakModel

namespace Ecma262.Runtime.WeakConstructors
open CollectionKeys.Methods

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h final : Heap} {o ctor proto : ObjectId} {r : Realm}
  {target : Value} {c : Cell}

def keep (h : Heap) (v : Value) := {h with keptAlive := h.keptAlive ++ [v]}

private def Kept (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.keepAlive v,out => final = keep h v ∧ out = .ok ()
  | _,.clearKept,out => final = {h with keptAlive := []} ∧ out = .ok ()
  | _,_,_ => True

private theorem kept {op : Command α} (step : Executes δ h op final out) :
    Kept h final op out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

theorem add_iff :
    Runs δ h (addToKeptObjects target) final out ↔ final = keep h target ∧ out = .ok () := by
  constructor
  · intro run
    cases run with
    | step cmd done => cases done; exact kept cmd
  · rintro ⟨rfl,rfl⟩; exact .step .keepAlive .done

theorem clear_iff :
    Runs δ h clearKeptObjects final out ↔ final = {h with keptAlive := []} ∧ out = .ok () := by
  constructor
  · intro run
    cases run with
    | step cmd done => cases done; exact kept cmd
  · rintro ⟨rfl,rfl⟩; exact .step .clearKept .done

def refSlot (proto : ObjectId) := ordinaryWithSlots (some proto) ["WeakRefTarget"]
def refCell (proto : ObjectId) (target : Value) : Cell :=
  {base := Ordinary.create (some proto), weakRefTarget := some (some target)}

def refHeap (h : Heap) (o proto : ObjectId) (target : Value) :=
  (keep (h.set o (refSlot proto)) target).set o (refCell proto target)

theorem ref_shape (h : Heap) (o proto : ObjectId) (v : Value) :
    (refHeap h o proto v).objects o = some (refCell proto v) ∧
    Instances.FreshOrdinary (refCell proto v) proto ∧
    (refCell proto v).hasInternalSlot .WeakRefTarget = true ∧
    (refCell proto v).undefinedSlots = [] ∧
    (refHeap h o proto v).keptAlive = h.keptAlive ++ [v] :=
  ⟨Heap.get_set ..,⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem allocate_throw {err : Abrupt} :
    Runs δ h (ordinaryCreateFromConstructor r ctor (fun realm => realm.weakProto .ref)
        ["WeakRefTarget"]) final (.error err) ↔
      Runs δ h (getPrototypeFromConstructor r ctor (fun realm => realm.weakProto .ref))
        final (.error err) := by
  unfold ordinaryCreateFromConstructor
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Conventions.question_iff]
  constructor
  · rintro (⟨_,_,_,alloc⟩|⟨_,run,eq⟩)
    · obtain ⟨_,_,_,bad⟩ := ArrayInstances.alloc_iff.mp alloc
      contradiction
    · cases eq; exact run
  · exact fun run => .inr ⟨_,run,rfl⟩

/-- Complete case split for construction. Invalid targets are rejected
before the prototype getter. On success, the new target's realm selects
the fallback prototype and the *current agent* keeps the target. -/
theorem ref_iff :
    Runs δ h (weakRefConstructor r (some ctor) target) final out ↔
    if Identity.language h target then
      (∃ before proto o, Runs δ h (getPrototypeFromConstructor r ctor (fun owner =>
        owner.weakProto .ref)) before (.ok proto) ∧ before.objects o = none ∧
        final = refHeap before o proto target ∧ out = .ok o) ∨
      (∃ err, Runs δ h (getPrototypeFromConstructor r ctor (fun owner =>
        owner.weakProto .ref)) final (.error err) ∧ out = .error err)
    else final = h ∧ out = .error (.fault .typeError) := by
  simp only [weakRefConstructor,Bind.bind,weak_at]
  cases valid : Identity.language h target
  · exact finish
  · simp only [ite_true]
    rw [Conventions.question_iff]
    apply or_congr
    constructor
    · rintro ⟨_,id,alloc,tail⟩
      obtain ⟨before,p,read,fresh,rfl⟩ := Instances.constructor_iff.mp alloc
      cases tail with
      | step cmd more =>
        obtain ⟨rfl,rfl⟩ := kept cmd
        have live : (keep (before.set id (refSlot p)) target).objects id =
            some (refSlot p) := Heap.get_set ..
        dsimp only [Program.bind] at more
        erw [read_at live,write_at live] at more
        cases more
        exact ⟨before,p,id,read,fresh,rfl,rfl⟩
    · rintro ⟨before,p,id,read,fresh,rfl,rfl⟩
      have live : (keep (before.set id (refSlot p)) target).objects id =
          some (refSlot p) := Heap.get_set ..
      exact ⟨_,id,Instances.constructor_iff.mpr ⟨_,_,read,fresh,rfl⟩,
        .step .keepAlive (.step (.read live) (.step (.write live) .done))⟩
    · simp only [allocate_throw]

theorem deref_iff (found : h.objects o = some c) :
    Runs δ h (weakRefPrototypeDeref (.object o)) final out ↔
      match c.weakRefTarget with
      | none => final = h ∧ out = .error (.fault .typeError)
      | some none => final = h ∧ out = .ok .undefined
      | some (some v) => final = δ.derefHeap h v ∧ out = .ok (δ.derefResult v) := by
  simp only [weakRefPrototypeDeref,Bind.bind,requireObject,done_bind,read_at found]
  cases slot : c.weakRefTarget with
  | none => exact finish
  | some value =>
    cases value with
    | none => exact finish
    | some v => exact WeakModel.target_iff

theorem visible_ref (run : Runs δ h (weakRefPrototypeDeref (.object o)) final (.ok target))
    (defined : target ≠ .undefined) :
    δ.maskedTarget target = false ∧ target ∈ final.keptAlive ∧
      ∃ c, final.objects o = some c ∧ c.weakRefTarget = some (some target) := by
  cases run with
  | step cmd tail =>
    obtain ⟨cell,live,rfl,eq⟩ := EnvironmentRecords.evidence cmd
    cases eq
    have first := (deref_iff live).mp (Runs.step cmd tail)
    split at first
    · cases first.2
    · obtain ⟨_,bad⟩ := first
      cases bad
      contradiction
    · rename_i v slot
      cases mask : δ.maskedTarget v <;>
        simp only [Dispatch.derefHeap,Dispatch.derefResult,mask,Bool.false_eq_true,
          ite_false,ite_true,Except.ok.injEq] at first
      · obtain ⟨rfl,rfl⟩ := first
        exact ⟨mask,by simp,cell,live,slot⟩
      · exact False.elim (defined first.2)

theorem dereferenced (run : Runs δ h (weakRefPrototypeDeref (.object o)) final (.ok target))
    (defined : target ≠ .undefined) :
    target ∈ final.keptAlive ∧
      ∃ c, final.objects o = some c ∧ c.weakRefTarget = some (some target) :=
  (visible_ref run defined).2

/-- Two actual dereferences separated by an atomic sweep. The target
is kept even when another agent has a different local name for it. -/
theorem read_twice {Q : Type u} {p : WeakModel.Continuation Q} {w : WeakProcessing.World}
    (sweep : WeakModel.Sweep p w) (posted : Nat → WeakProcessing.Requests)
    (first : Runs δ h (weakRefPrototypeDeref (.object o)) (w a) (.ok target))
    (defined : target ≠ .undefined) :
    let after := sweep.clear posted a
    Runs δ after (weakRefPrototypeDeref (.object o)) (keep after target) (.ok target) := by
  obtain ⟨mask,held,_,live,slot⟩ := visible_ref first defined
  obtain ⟨d,seen,saved⟩ := sweep.alias_survives posted held rfl live slot
  rw [deref_iff seen,saved]
  simp [Dispatch.derefHeap,Dispatch.derefResult,mask,keep]

theorem constructed_kept {Q : Type u} {env : JobSchedule.Environment}
    {t : JobSchedule.Trace} (host : WeakModel.HostHooks env t Q) {a n m : Nat}
    (made : Runs δ h (weakRefConstructor r (some ctor) target) (t.heap n a) (.ok o))
    (le : n ≤ m) (same : ∀ i, n ≤ i → i < m → host.synchronous i a) :
    target ∈ (t.heap m a).keptAlive := by
  apply host.kept_through_sequence le _ same
  have evidence := ref_iff.mp made
  split at evidence
  · rcases evidence with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,bad⟩
    · rw [eq]; simp [(ref_shape ..).2.2.2.2]
    · contradiction
  · obtain ⟨_,bad⟩ := evidence
    contradiction

end Ecma262.Runtime.WeakConstructors
