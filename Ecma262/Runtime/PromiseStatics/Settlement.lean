module

public import Ecma262.Runtime.PromiseAudit
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.ProxyAudit.Access
public import Ecma262.Runtime.OperatorsAudit.Binary

@[expose] public section

namespace Ecma262.Runtime.PromiseStatics
open ReferenceRecords
open PromiseAudit (Has capability)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h mid final : Heap} {r : Realm} {ctor x : Value}
    {cap : PromiseCapability} {fn : ObjectId} {e : Abrupt}

/-- The constructor's return object and executor assignments can be
arbitrary, including identical callbacks or an unbranded result. -/
def Supplied (δ : Dispatch) (r : Realm) (ctor : Value)
    (h mid : Heap) (cap : PromiseCapability) : Prop :=
  ∃ fn id before executor,
    ctor = .object fn ∧ Has h Cell.constructor fn ∧ h.promiseRecords id = none ∧
    Runs δ (PromiseAudit.store h id (.executor .undefined .undefined))
      (createPromiseClosure r (.executor id) 2) before (.ok executor) ∧
    Runs δ before (construct fn [.object executor]) mid (.ok cap.promise) ∧
    mid.promiseRecords id = some (.executor (.object cap.resolve) (.object cap.reject)) ∧
    Has mid Cell.callable cap.resolve ∧ Has mid Cell.callable cap.reject

theorem supplied :
    capability δ r ctor h mid (.ok cap) ↔ Supplied δ r ctor h mid cap := by
  rw [← PromiseAudit.run_capability]
  exact PromiseAudit.capability_iff

def callback (reject : Bool) (cap : PromiseCapability) :=
  if reject then cap.reject else cap.resolve

theorem Supplied.callable (ready : Supplied δ r ctor h mid cap) (reject : Bool) :
    Has mid Cell.callable (callback reject cap) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b⟩ := ready
  cases reject
  · exact a
  · exact b

theorem call_iff (live : Has h Cell.callable fn) (recv : Value) (args : List Value) :
    dispatchCall δ (.object fn) recv args h final out ↔
    method δ fn (.call recv args) h final out := by
  obtain ⟨_,found,can⟩ := live
  unfold dispatchCall
  constructor
  · rintro (⟨_,_,⟨_,read,rfl,eq⟩,go⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq; rw [found] at read; cases read; rwa [ite_eq_left can] at go
    · contradiction
  · exact fun go => .inl ⟨_,_,⟨_,found,rfl,rfl⟩,by simpa only [can,ite_true] using go⟩

/-- The resolver's normal result is discarded. If it throws, its error
and the full resulting heap supersede the original value. -/
def settle (δ : Dispatch) (r : Realm) (ctor x : Value) (reject : Bool) : Effect ObjectId :=
  fun h final out =>
    (∃ e, capability δ r ctor h final (.error e) ∧ out = .error e) ∨
    ∃ mid cap report, Supplied δ r ctor h mid cap ∧
      method δ (callback reject cap) (.call .undefined [x]) mid final report ∧
      out = report.map (fun _ => cap.promise)

theorem settle_iff {reject : Bool} :
    (followed (capability δ r ctor) fun cap =>
      followed (dispatchCall δ (.object (callback reject cap)) .undefined [x]) fun _ =>
        success cap.promise) = settle δ r ctor x reject := by
  funext a z out; apply propext
  constructor
  · rintro (⟨_,_,got,run⟩|bad)
    · have ready := supplied.mp got
      have live := ready.callable reject
      rcases run with ⟨_,_,ok,rfl,rfl⟩|⟨_,bad,rfl⟩
      · exact .inr ⟨_,_,_,ready,(call_iff live _ _).mp ok,rfl⟩
      · exact .inr ⟨_,_,_,ready,(call_iff live _ _).mp bad,rfl⟩
    · exact .inl bad
  · rintro (bad|⟨_,_,report,ready,go,rfl⟩)
    · exact .inr bad
    · refine .inl ⟨_,_,supplied.mpr ready,?_⟩
      have action := (call_iff (ready.callable reject) _ _).mpr go
      cases report with
      | ok v => exact .inl ⟨_,_,action,rfl,rfl⟩
      | error e => exact .inr ⟨_,action,rfl⟩

theorem settled (ctor : ObjectId) :
    PromiseAudit.useCapability δ r ctor x = settle δ r (.object ctor) x false :=
  settle_iff (reject := false)

def wrap (p : Effect ObjectId) : Effect Value := followed p fun o => success (.object o)

theorem wrapped {p : Effect ObjectId} :
    wrap p h final out ↔ ∃ report, p h final report ∧ out = report.map Value.object := by
  constructor
  · rintro (⟨_,_,ok,rfl,rfl⟩|⟨_,bad,rfl⟩)
    · exact ⟨_,ok,rfl⟩
    · exact ⟨_,bad,rfl⟩
  · rintro ⟨(_|_),go,rfl⟩
    · exact .inr ⟨_,go,rfl⟩
    · exact .inl ⟨_,_,go,rfl,rfl⟩

theorem rejected : PromiseAudit.rejected δ r ctor x = wrap (settle δ r ctor x true) := by
  simp only [wrap,← settle_iff,OperatorsAudit.followed_assoc,followed_success,
    PromiseAudit.rejected,callback,ite_true]

theorem reject : run δ (PromiseFn.reject r ctor x) = wrap (settle δ r ctor x true) := by
  rw [PromiseAudit.static_reject,rejected]

end Ecma262.Runtime.PromiseStatics
