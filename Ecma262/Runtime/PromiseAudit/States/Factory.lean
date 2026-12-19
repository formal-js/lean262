module

public import Ecma262.Runtime.PromiseAudit.States.Adoption

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open ReferenceRecords RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {δ : Dispatch} {h f : Heap} {r caller : Realm} {o other fn yes no : ObjectId}
    {id : RecordId} {opts : ScriptSyntax.Options} {i k : Nat}

def Extends (h f : Heap) : Prop :=
  (∀ obj c, h.objects obj = some c → f.objects obj = some c) ∧
  (∀ recId p, h.promiseRecords recId = some p → f.promiseRecords recId = some p)

theorem Extends.installed (e : Extends h f) (live : Installed r h i) : Installed r f i :=
  ⟨e.1 _ _ live.ctor,e.1 _ _ live.proto,fun _ _ _ _ mem => e.1 _ _ (live.methods _ _ _ _ mem)⟩

theorem Extends.thenCode (e : Extends h f) (code : Code r h fn op) : Code r f fn op := by
  obtain ⟨_,live,flavor,owner,callable⟩ := code.live
  exact ⟨_,e.1 _ _ live,flavor,owner,callable⟩

theorem Extends.trans {g : Heap} (e : Extends h f) (next : Extends f g) : Extends h g :=
  ⟨fun _ _ ok => next.1 _ _ (e.1 _ _ ok),fun _ _ ok => next.2 _ _ (e.2 _ _ ok)⟩

theorem Extends.store (empty : h.promiseRecords id = none) (p : PromiseRecord) :
    Extends h (PromiseAudit.store h id p) := by
  refine ⟨fun _ _ live => live,?_⟩
  intro j old live
  have ne : j ≠ id := fun eq => by subst j; rw [empty] at live; contradiction
  simp only [PromiseAudit.store,ite_eq_right ne,live]

theorem Extends.add (empty : h.objects o = none) (c : Cell) : Extends h (h.set o c) := by
  refine ⟨?_,fun _ _ live => live⟩
  intro obj cell live
  have ne : obj ≠ o := fun eq => by subst obj; rw [empty] at live; contradiction
  exact (Heap.get_other _ _ _ _ ne).trans live

theorem Extends.closure (empty : h.objects o = none) (r : Realm) (op : PromiseClosure) (n : Nat) :
    Extends h (close h r o op n) := by
  refine ⟨?_,fun _ _ live => live⟩
  intro obj cell live
  have ne : obj ≠ o := fun eq => by subst obj; rw [empty] at live; contradiction
  exact (unchanged _ _ _ _ _ ne).trans live

def supply (r : Realm) (h : Heap) (o : ObjectId) (k : Nat) (id : RecordId) :=
  let saved := store h id (.once (some o))
  let first := close saved r ⟨k⟩ (.resolve id false) 1
  close first r ⟨k+1⟩ (.resolve id true) 1

theorem supply_pair (r : Realm) (o : ObjectId)
    (clear : Clear ⟨h,k⟩) (empty : h.promiseRecords id = none) :
    let f := supply r h o k id
    Runs (ecmaDispatch caller opts) h (createResolvingFunctions r o) f (.ok (⟨k⟩,⟨k+1⟩)) ∧
    Pair r f id ⟨k⟩ ⟨k+1⟩ ∧ Available f id o ∧ Extends h f ∧ Clear ⟨f,k+2⟩ := by
  intro f
  let saved := store h id (.once (some o))
  let first := close saved r ⟨k⟩ (.resolve id false) 1
  have clear₀ : Clear ⟨saved,k⟩ := clear
  have clear₁ : Clear ⟨first,k+1⟩ := clear₀.advance _ _ _ _
  have a : saved.objects ⟨k⟩ = none := clear₀ _ (Nat.le_refl _)
  have b : first.objects ⟨k+1⟩ = none := clear₁ _ (Nat.le_refl _)
  have ya : f.objects ⟨k⟩ = some (closure r (.resolve id false) 1) :=
    (unchanged _ _ _ _ _ (by simp)).trans (closed _ _ _ _ _)
  have nb : f.objects ⟨k+1⟩ = some (closure r (.resolve id true) 1) := closed _ _ _ _ _
  refine ⟨?_,⟨(closure_entry ya).code,(closure_entry nb).code⟩,stored _ _ _,
    (Extends.store empty _).trans ((Extends.closure a _ _ _).trans (Extends.closure b _ _ _)),
    clear₁.advance _ _ _ _⟩
  change run _ _ _ _ _
  rw [run_pair]
  exact .inl ⟨_,id,⟨_,empty,rfl,rfl⟩,.inl ⟨_,_,create_closure _ _ _ a,
    .inl ⟨_,_,create_closure _ _ _ b,rfl,rfl⟩⟩⟩

def vacant (h : Heap) (j : Nat) := ∀ id : RecordId, j ≤ id.index → h.promiseRecords id = none

def start (r : Realm) (h : Heap) (k j : Nat) :=
  close (store h ⟨j⟩ (.executor .undefined .undefined)) r ⟨k⟩ (.executor ⟨j⟩) 2

def beforeCall (r : Realm) (h : Heap) (k j : Nat) :=
  let initialHeap := entered r r.promiseConstructor (start r h k j)
  supply r (initialHeap.set ⟨k+1⟩ (initial r.promiseProto)) ⟨k+1⟩ (k+2) ⟨j+1⟩

def finish (r : Realm) (h : Heap) (k j : Nat) :=
  let captured := store (beforeCall r h k j) ⟨j⟩ (.executor (.object ⟨k+2⟩) (.object ⟨k+3⟩))
  {captured with contexts := h.contexts}

def capAt (k : Nat) : PromiseCapability := ⟨⟨k+1⟩,⟨k+2⟩,⟨k+3⟩⟩

/-- Stronger frame for constructing a second or subsequent promise.
Retain every old record, object, job and the next interval of free
identities. This is used below for both adoption and ordinary then. -/
theorem factory (live : Installed r h i) (clear : Clear ⟨h,k⟩) {j : Nat} (free : vacant h j) :
    let f := finish r h k j
    Runs (ecmaDispatch caller opts) h (newPromiseCapability r (.object r.promiseConstructor))
      f (.ok (capAt k)) ∧
    Extends h f ∧ f.objects ⟨k+1⟩ = some (initial r.promiseProto) ∧
    Pair r f ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩ ∧ Available f ⟨j+1⟩ ⟨k+1⟩ ∧
    Clear ⟨f,k+4⟩ ∧ vacant f (j+2) ∧ f.promiseJobs = h.promiseJobs := by
  intro f
  let δ := ecmaDispatch caller opts
  let exec := start r h k j
  let inside := entered r r.promiseConstructor exec
  let alloc := inside.set ⟨k+1⟩ (initial r.promiseProto)
  let both := beforeCall r h k j
  let done := store both ⟨j⟩ (.executor (.object ⟨k+2⟩) (.object ⟨k+3⟩))
  have fr : h.promiseRecords ⟨j⟩ = none := free _ (Nat.le_refl _)
  have fe : h.objects ⟨k⟩ = none := clear _ (Nat.le_refl _)
  let saved₀ := store h ⟨j⟩ (.executor .undefined .undefined)
  have same : Extends h inside :=
    (Extends.store fr (.executor .undefined .undefined)).trans
      (Extends.closure (h := saved₀) (o := ⟨k⟩) fe r (.executor ⟨j⟩) 2)
  have l := same.installed live
  have clear₁ : Clear ⟨inside,k+1⟩ := (show Clear ⟨saved₀,k⟩ from clear).advance r (.promiseClosure (.executor ⟨j⟩)) 2 JSString.empty
  have fo : inside.objects ⟨k+1⟩ = none := clear₁ _ (Nat.le_refl _)
  have clear₂ : Clear ⟨alloc,k+2⟩ := by
    intro x high
    have ne : x ≠ ⟨k+1⟩ := fun eq => by subst x; exact Nat.not_succ_le_self _ high
    exact (Heap.get_other _ _ _ _ ne).trans (clear₁ _ (Nat.le_of_succ_le high))
  have fs : alloc.promiseRecords ⟨j+1⟩ = none := by
    change saved₀.promiseRecords ⟨j+1⟩ = _
    simp [saved₀,store,free ⟨j+1⟩ (Nat.le_succ _)]
  obtain ⟨made,pair,available,extends₃,tail⟩ := supply_pair (caller := caller) (opts := opts)
    r ⟨k+1⟩ clear₂ fs
  have later : Extends inside both := (Extends.add fo _).trans extends₃
  have executor : inside.objects ⟨k⟩ = some (closure r (.executor ⟨j⟩) 2) := closed _ _ _ _ _
  have saved : both.promiseRecords ⟨j⟩ = some (.executor .undefined .undefined) :=
    later.2 _ _ (stored _ _ _)
  have run : Runs δ both (call (.object ⟨k⟩) .undefined [.object ⟨k+2⟩,.object ⟨k+3⟩])
      done (.ok .undefined) := call_executor (closure_entry (later.1 _ _ executor)).code saved _ _
  have inner : Runs δ inside (promiseConstructor r (some r.promiseConstructor) (.object ⟨k⟩))
      done (.ok ⟨k+1⟩) := by
    refine created.mpr ⟨_,inside,r.promiseProto,rfl,⟨_,executor,rfl⟩,l.select,fo,?_⟩
    change ReferenceRecords.run δ _ _ _ _ at made
    rw [run_pair] at made
    change ReferenceRecords.run δ _ _ _ _ at run
    rw [run_call] at run
    exact .inl ⟨_,_,made,_,_,run,rfl,rfl⟩
  have code : Constructor r exec r.promiseConstructor :=
    ⟨_,l.ctor,rfl,rfl,rfl,rfl⟩
  have mk : Runs δ exec (construct r.promiseConstructor [.object ⟨k⟩]) f (.ok ⟨k+1⟩) :=
    code.construct (args := [.object ⟨k⟩]) inner
  have ext : Extends h f := by
    refine ⟨(same.trans later).1,?_⟩
    intro x p old
    have ne : x ≠ ⟨j⟩ := fun eq => by subst x; rw [fr] at old; contradiction
    change done.promiseRecords x = _
    simp only [done,store,ite_eq_right ne]
    exact (same.trans later).2 _ _ old
  have pairF : Pair r f ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩ := same_code (h := both) (fun _ _ e => e) pair
  refine ⟨?_,ext,extends₃.1 _ _ (Heap.get_set _ _ _),pairF,?_,tail,?_,rfl⟩
  · obtain ⟨_,a,_,_,ca⟩ := pairF.resolve.live
    obtain ⟨_,b,_,_,cb⟩ := pairF.reject.live
    exact capability_iff.mpr ⟨_,⟨j⟩,exec,⟨k⟩,rfl,⟨_,live.ctor,rfl⟩,fr,
      create_closure _ _ _ fe,mk,stored both _ _,⟨_,a,ca⟩,⟨_,b,cb⟩⟩
  · change done.promiseRecords ⟨j+1⟩ = _
    simp only [done,store,ite_eq_right (show (⟨j+1⟩ : RecordId) ≠ ⟨j⟩ by simp)]
    exact available
  · intro x high
    have a : x ≠ ⟨j⟩ := fun eq => by subst x; simp at high <;> omega
    have b : x ≠ ⟨j+1⟩ := fun eq => by subst x; simp at high <;> omega
    change done.promiseRecords x = _
    simp only [done,store,ite_eq_right a]
    change (store alloc ⟨j+1⟩ (.once (some ⟨k+1⟩))).promiseRecords x = _
    simp only [store,ite_eq_right b]
    change saved₀.promiseRecords x = _
    simp only [saved₀,store,ite_eq_right a]
    exact free x (by omega)

end Ecma262.Runtime.PromiseAudit.States
