module

public import Ecma262.Runtime.PromiseHandlers.Standard

@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States RealmStages ReferenceRecords HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {fn o ctor a b : ObjectId} {recv v : Value} {args : List Value}
    {i j k : Nat} {s : PromiseState} {side : Bool}
local notation "dispatch" => ecmaDispatch caller opts

def posted (r : Realm) (h : Heap) (s : PromiseState) (cap : PromiseCapability)
    (o thunk : ObjectId) : Heap :=
  match s with
  | .pending .. => h
  | .fulfilled x => Fields.posted h (.reaction ⟨some cap,false,some ⟨thunk,none⟩⟩ x) (some r)
  | .rejected err => Fields.posted (Rejections.event h o .handle)
      (.reaction ⟨some cap,true,none⟩ err) none

def marked (r : Realm) (s : PromiseState) (cap : PromiseCapability) (thunk : ObjectId) :=
  Rejections.marked (plain r s) s (some cap) (some ⟨thunk,none⟩) none

def waiting (r : Realm) (h : Heap) (i k j : Nat) (s : PromiseState) (o thunk : ObjectId) :=
  let made := finish r (entered r ⟨i+11⟩ h) k j
  let last := (posted r made s (capAt k) o thunk).set o (marked r s (capAt k) thunk)
  {last with contexts := h.contexts}

/-- Only the fulfillment branch has a restoring closure. The missing
rejection handler entails a null realm for the bypass reaction. -/
theorem one_reaction (code : Code r h a (.promiseClosure (.thunk v side)))
    (o : ObjectId) (s : PromiseState) (cap : PromiseCapability) :
    Rejections.schedule dispatch r (Rejections.handleStart h o ⟨s,false⟩)
      (posted r h s cap o a) s (some cap) (some ⟨a,none⟩) none := by
  cases s
  · rfl
  · exact States.enqueue code _ _ _
  · exact .step .enqueuePromise .done

structure Waiting (r : Realm) (h f : Heap) (s : PromiseState) (o a : ObjectId)
    (v : Value) (side : Bool) (k j : Nat) : Prop where
  reaction : Observed h f s (some (capAt k)) (some ⟨a,none⟩) none
  source : f.objects o = some (marked r s (capAt k) a)
  restore : Code r f a (.promiseClosure (.thunk v side))
  downstream : f.objects ⟨k+1⟩ = some (initial r.promiseProto)
  pair : Pair r f ⟨j+1⟩ ⟨k+2⟩ ⟨k+3⟩
  available : Available f ⟨j+1⟩ ⟨k+1⟩

theorem wait_then (live : Installed r h i) (cell : h.objects o = some (plain r s))
    (code : Code r h a (.promiseClosure (.thunk v side))) (clear : Clear ⟨h,k⟩)
    (free : vacant h j) :
    let f := waiting r h i k j s o a
    Runs dispatch h (invokeValue r (.object o) (key "then") [.object a]) f
      (.ok (.object (capAt k).promise)) ∧ Waiting r h f s o a v side k j := by
  intro f
  let inside := entered r ⟨i+11⟩ h
  let made := finish r inside k j
  let start := posted r made s (capAt k) o a
  let last := start.set o (marked r s (capAt k) a)
  have enter : Extends h inside := ⟨fun _ _ a => a,fun _ _ a => a⟩
  have insideLive := enter.installed live
  obtain ⟨new,keep,pending,pair,valid,_⟩ :=
    factory (caller := caller) (opts := opts) (k := k) (j := j) insideLive clear free
  have same : Extends h made := enter.trans keep
  have handler := same.thenCode code
  have step : Rejections.Installed dispatch r o made last (plain r s) ⟨s,false⟩
      (some (capAt k)) (some ⟨a,none⟩) none (.object (capAt k).promise) :=
    ⟨start,one_reaction handler _ _ _,rfl,rfl⟩
  have run : Runs dispatch inside (PromiseFn.thenDo r (.object o) (.object a) .undefined)
      last (.ok (.object (capAt k).promise)) :=
    snapshot.mpr ⟨made,⟨s,false⟩,capAt k,_,_,
      ⟨_,inside,r.promiseConstructor,made,made,cell,rfl,States.choose insideLive cell,
        new,States.callback handler,.done⟩,⟨_,same.1 _ _ cell,rfl,step⟩⟩
  have later : Extends made start := by
    cases s <;> exact ⟨fun _ _ seen => seen,fun _ _ seen => seen⟩
  have atO := same.1 _ _ cell
  have still (q : ObjectId) (ne : q ≠ o) : f.objects q = made.objects q := by
    change last.objects q = made.objects q
    rw [show last.objects q = start.objects q from Heap.get_other _ _ _ _ ne]
    cases s <;> rfl
  have off {q : ObjectId} (index : k ≤ q.id) : q ≠ o := by
    intro id
    have fresh : h.objects q = none := clear _ index
    rw [id,cell] at fresh
    contradiction
  have method : Code r h ⟨i+11⟩ (.promiseMethod .thenDo) := live.code (.head _)
  refine ⟨use_then live cell ((method.call_iff _ _).mpr (active_normal.mpr ⟨last,run,rfl⟩)),
    ?_,Heap.get_set _ _ _,?_,(still _ (off (Nat.le_succ _))).trans pending,?_,?_⟩
  · obtain ⟨front,fy,ry,pend,done⟩ := observed step
    exact ⟨front,fy,ry,pend,done⟩
  · exact preserve handler (still _ (away handler atO))
  · exact ⟨preserve pair.resolve (still _ (off (by simp))),
      preserve pair.reject (still _ (off (by simp)))⟩
  · exact later.2 _ _ valid

theorem identity_resolve (live : Installed r h i) (cell : h.objects o = some (plain r s)) :
    Runs dispatch h (promiseResolve r r.promiseConstructor (.object o)) h (.ok o) := by
  have constructor : Runs dispatch h (get o (key "constructor")) h
      (.ok (.object r.promiseConstructor)) := by
    let k := key "constructor"
    refine .step (.invoke cell (body := ordinaryGet o k (.object o)) rfl ?_) .done
    refine .step (.invoke cell (body := .done none) rfl .done) ?_
    refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
    refine .step (.invoke live.proto (body := ordinaryGet r.promiseProto k (.object o)) rfl ?_) .done
    exact .step (.invoke live.proto (body := .done ((inherited r i).base.own k)) rfl .done) .done
  change run _ _ _ _ _
  rw [run_promise,promise]
  refine .inl ⟨h,true,positive.mpr ⟨rfl,o,rfl,_,cell,rfl⟩,?_⟩
  simp only [ite_true,ArgumentAudit.expectObject,followed_success]
  exact .inl ⟨h,_,Conventions.method_iff.mp constructor,by simp [success]⟩

/-- Once PromiseResolve has produced an ordinary intrinsic promise, a
fresh zero-arity function is attached using its inherited then. -/
theorem continue_with (live : Installed r h i) (cell : h.objects o = some (plain r s))
    (clear : Clear ⟨h,k⟩) (free : vacant h j) (v : Value) (side : Bool) :
    let ready := close h r ⟨k⟩ (.thunk v side) 0
    let last := waiting r ready i (k+1) j s o ⟨k⟩
    Runs dispatch ready (invokeValue r (.object o) (key "then") [.object ⟨k⟩]) last
      (.ok (.object (capAt (k+1)).promise)) ∧ Waiting r h last s o ⟨k⟩ v side (k+1) j := by
  intro ready last
  have more : Clear ⟨ready,k+1⟩ := clear.advance r (.promiseClosure (.thunk v side)) 0 JSString.empty
  have keep : Extends h ready := Extends.closure (clear _ (Nat.le_refl _)) _ _ _
  have code : Code r ready ⟨k⟩ (.promiseClosure (.thunk v side)) :=
    (closure_entry (closed ..)).code
  obtain ⟨ran,obs,read,inner,pending,pair,valid⟩ :=
    wait_then (caller := caller) (opts := opts) (keep.installed live)
      (keep.1 _ _ cell) code more (j := j) free
  exact ⟨ran,⟨obs.prefixKept,obs.fulfilled,obs.rejected,obs.pending,obs.settled⟩,
    read,inner,pending,pair,valid⟩

end Ecma262.Runtime.PromiseHandlers
