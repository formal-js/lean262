module

public import Ecma262.Runtime.PromiseIteration.Public
public import Ecma262.Runtime.PromiseAudit.States.Delivery
public import Ecma262.Runtime.PromiseAudit.States.Factory

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration.Intrinsic
open ReferenceRecords
open PromiseAudit (Installed entered initial)
open PromiseAudit.States (capAt Available Spent Pair Extends vacant)
open RealmStages (Clear)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h f : Heap} {kind : Combinator} {opts : ScriptSyntax.Options}
  {i k j : Nat} {items : Value}
local notation "dispatch" => ecmaDispatch caller opts

theorem resolve (ins : Installed r h i) :
    getResolve dispatch r.promiseConstructor h h (.ok ⟨i+5⟩) := by
  apply resolve_ok.mpr
  have exactGet : TemplateAudit.Exact dispatch h (get r.promiseConstructor (key "resolve"))
      h (.object ⟨i+5⟩) := by
    apply ProxyAudit.exact_data (w := true) (e := false) (b := true) ins.ctor _ rfl
    exact ⟨rfl,fun _ => rfl⟩
  have mem : (i+5,lit "resolve",1,Builtin.promiseMethod .resolve) ∈ PromiseAudit.functions i := by
    simp [PromiseAudit.functions]
  exact ⟨Conventions.method_iff.mp exactGet.run,_,ins.methods _ _ _ _ mem,rfl⟩

def after (r : Realm) (kind : Combinator) (h : Heap) (i k j : Nat) :=
  PromiseAudit.States.finish r (entered r ⟨i+offset kind⟩ h) k j

/-- Properties of the freshly created intrinsic capability as it stands
immediately before the first GetIterator. -/
structure Ready (r : Realm) (h f : Heap) (i k j : Nat) : Prop where
  ins : Installed r f i
  kept : Extends h f
  pending : f.objects ⟨k+1⟩ = some (initial r.promiseProto)
  functions : Pair r f ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩
  available : Available f ⟨j+1⟩ ⟨k+1⟩
  objects : Clear ⟨f,k+4⟩
  records : vacant f (j+2)
  jobs : f.promiseJobs = h.promiseJobs
  events : f.rejectionEvents = h.rejectionEvents

theorem prepared (ins : Installed r h i) (clear : Clear ⟨h,k⟩) (empty : vacant h j)
    (kind : Combinator) :
    let before := entered r ⟨i+offset kind⟩ h
    let made := after r kind h i k j
    PromiseAudit.capability dispatch r (.object r.promiseConstructor) before made (.ok (capAt k)) ∧
      Ready r h made i k j := by
  intro before made
  have installed : Installed r before i := ⟨ins.ctor,ins.proto,ins.methods⟩
  obtain ⟨run,kept,pending,pair,valid,objects,records,jobs⟩ :=
    PromiseAudit.States.factory (caller := caller) (opts := opts) installed
      (k := k) (j := j) clear empty
  exact ⟨by rw [← PromiseAudit.run_capability]; exact run,
    kept.installed installed,kept,pending,pair,valid,objects,records,jobs,rfl⟩

theorem through_iterator (ins : Installed r h i) (clear : Clear ⟨h,k⟩) (empty : vacant h j)
    (kind : Combinator) (items : Value)
    (rest :
      let made := after r kind h i k j
      Ready r h made i k j →
      (∃ a e, ArgumentAudit.sync dispatch r items made a (.error e) ∧
         AsyncFromSyncAudit.decline dispatch r (capAt k) e a f (.ok (.object ⟨k+1⟩))) ∨
      ∃ a it b reply, ArgumentAudit.sync dispatch r items made a (.ok it) ∧
         perform dispatch r kind it r.promiseConstructor (capAt k) ⟨i+5⟩ a b (.ok reply) ∧
         finish dispatch r (capAt k) reply b f (.ok (.object ⟨k+1⟩))) :
    Runs dispatch h (publicCall r kind (.object r.promiseConstructor) [items])
      {f with contexts := h.contexts} (.ok (.object ⟨k+1⟩)) := by
  obtain ⟨made,ready⟩ := prepared (caller := caller) (opts := opts) ins clear empty kind
  apply (public_iff (by_index ins kind)).mpr
  refine ⟨f,separate_iff.mpr (.inr ⟨_,_,_,rfl,made,?_⟩),rfl⟩
  refine begin_iff.mpr (.inr ⟨_,_,resolve ready.ins,?_⟩)
  rcases rest ready with bad|⟨_,_,_,_,sync,body,last⟩
  · exact .inl bad
  · exact .inr ⟨_,_,_,_,sync,sync_open sync,body,last⟩

def noniterable (r : Realm) (kind : Combinator) (h : Heap) (i k j : Nat) :=
  let made := after r kind h i k j
  let failed := made.set ⟨k+4⟩ (errorCell (r.errorProto (.native .typeError)))
  let denied := PromiseAudit.States.delivered r failed ⟨k+1⟩ ⟨j+1⟩ true (.object ⟨k+4⟩)
  {denied with contexts := h.contexts}

/-- A real GetIterator failure, applied to every installed method, calls
the newly created rejecting closure and returns the same promise. The
reason in its rejection state is the allocated TypeError, the once
record is consumed, and the host rejection report is appended. -/
theorem rejected (ins : Installed r h i) (clear : Clear ⟨h,k⟩) (empty : vacant h j)
    (kind : Combinator) :
    let last := noniterable r kind h i k j
    Runs dispatch h (publicCall r kind (.object r.promiseConstructor) [.null]) last
        (.ok (.object ⟨k+1⟩)) ∧
      last.objects ⟨k+1⟩ = some (PromiseAudit.States.plain r (.rejected (.object ⟨k+4⟩))) ∧
      last.objects ⟨k+4⟩ = some (errorCell (r.errorProto (.native .typeError))) ∧
      Spent last ⟨j+1⟩ ∧ last.rejectionEvents = h.rejectionEvents ++ [(⟨k+1⟩,false)] ∧
      last.promiseJobs = h.promiseJobs ∧ last.contexts = h.contexts := by
  obtain ⟨_,ready⟩ := prepared (caller := caller) (opts := opts) ins clear empty kind
  have submit := fun f => through_iterator (caller := caller) (opts := opts) (f := f)
    ins clear empty kind .null
  unfold noniterable
  generalize eq : after r kind h i k j = made at ready submit ⊢
  let failed := made.set ⟨k+4⟩ (errorCell (r.errorProto (.native .typeError)))
  let denied := PromiseAudit.States.delivered r failed ⟨k+1⟩ ⟨j+1⟩ true (.object ⟨k+4⟩)
  intro last
  obtain ⟨found,spent,other,_,_,_⟩ := PromiseAudit.States.delivered_at r failed
    ⟨k+1⟩ ⟨j+1⟩ true (.object ⟨k+4⟩)
  have ne : (⟨k+4⟩ : ObjectId) ≠ ⟨k+1⟩ := by simp
  refine ⟨?_,found,(other _ ne).trans (Heap.get_set ..),spent,?_,ready.jobs,rfl⟩
  · apply submit denied
    intro _ ready
    have room : made.objects ⟨k+4⟩ = none := ready.objects _ (Nat.le_refl _)
    have preserve : Extends made failed := Extends.add room _
    have sync : ArgumentAudit.sync dispatch r .null made made (.error (.fault .typeError)) :=
      .inr ⟨_,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩,rfl⟩
    have send : Runs dispatch failed (call (.object ⟨k+3⟩) .undefined [.object ⟨k+4⟩]) denied
        (.ok .undefined) :=
      PromiseAudit.States.send (preserve.thenCode ready.functions.reject)
        (preserve.1 _ _ ready.pending) ready.available (fun e => by cases e)
    change run dispatch _ _ _ _ at send
    rw [run_call] at send
    exact .inl ⟨_,_,sync,decline_fault.mpr ⟨_,room,deliver_iff.mpr (.inl ⟨_,send,rfl⟩)⟩⟩
  · exact congrArg (fun events => events ++ [(⟨k+1⟩,false)]) ready.events

end Ecma262.Runtime.PromiseIteration.Intrinsic
