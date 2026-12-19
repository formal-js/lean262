module

public import Ecma262.Runtime.PromiseAudit.States.Factory

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open HostLayer RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {h f : Heap} {r caller : Realm} {o fn yes no : ObjectId} {y n op : Builtin}
    {opts : ScriptSyntax.Options} {i k j : Nat} {s : PromiseState}

def plain (r : Realm) (s : PromiseState) : Cell :=
  {initial r.promiseProto with promise := some ⟨s,false⟩}

theorem choose (live : Installed r h i) (cell : h.objects o = some (plain r s)) :
    Runs (ecmaDispatch caller opts) h (speciesConstructor r o r.promiseConstructor) h
      (.ok r.promiseConstructor) := by
  apply selected _ (live.getter_run (.object r.promiseConstructor)) ⟨_,live.ctor,rfl⟩
  let k := key "constructor"
  refine .step (.invoke cell (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke cell (body := .done none) rfl .done) ?_
  refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
  refine .step (.invoke live.proto (body := ordinaryGet r.promiseProto k (.object o)) rfl ?_) .done
  exact .step (.invoke live.proto (body := .done ((inherited r i).base.own k)) rfl .done) .done

theorem callback (code : Code r h fn op) :
    Runs (ecmaDispatch caller opts) h (promiseHandler r.browser (.object fn)) h
      (.ok (some ⟨fn,none⟩)) := by
  obtain ⟨_,found,_,_,callable⟩ := code.live
  rw [Fields.handler found,callable]
  exact ⟨none,(Fields.capture (cb := ⟨fn,none⟩)).mp (JobCallback.unchanged_make _ _ rfl) |>.2,rfl⟩

theorem enqueue (code : Code r h fn op) (cap : PromiseCapability) (side : Bool) (v : Value) :
    let react : PromiseReaction := ⟨some cap,side,some ⟨fn,none⟩⟩
    Runs (ecmaDispatch caller opts) h (enqueueReaction r react v)
      (Fields.posted h (.reaction react v) (some r)) (.ok ()) := by
  obtain ⟨_,found,_,owner,_⟩ := code.live
  exact Fields.reaction (jobOwner found owner)

def staged (r : Realm) (h : Heap) (s : PromiseState) (cap : PromiseCapability)
    (o yes no : ObjectId) : Heap :=
  match s with
  | .pending .. => h
  | .fulfilled v => Fields.posted h (.reaction ⟨some cap,false,some ⟨yes,none⟩⟩ v) (some r)
  | .rejected v => Fields.posted (Rejections.event h o .handle)
      (.reaction ⟨some cap,true,some ⟨no,none⟩⟩ v) (some r)

def attached (r : Realm) (s : PromiseState) (cap : PromiseCapability) (yes no : ObjectId) :=
  Rejections.marked (plain r s) s (some cap) (some ⟨yes,none⟩) (some ⟨no,none⟩)

def afterThen (r : Realm) (h : Heap) (i k j : Nat) (s : PromiseState) (o yes no : ObjectId) :=
  let made := finish r (entered r ⟨i+11⟩ h) k j
  let last := (staged r made s (capAt k) o yes no).set o (attached r s (capAt k) yes no)
  {last with contexts := h.contexts}

theorem stage (first : Code r h yes y) (second : Code r h no n) (o : ObjectId)
    (s : PromiseState) (cap : PromiseCapability) :
    Rejections.schedule (ecmaDispatch caller opts) r
      (Rejections.handleStart h o ⟨s,false⟩) (staged r h s cap o yes no) s (some cap)
      (some ⟨yes,none⟩) (some ⟨no,none⟩) := by
  cases s
  · rfl
  · exact enqueue first _ _ _
  · have keep : Extends h (Rejections.event h o .handle) := ⟨fun _ _ a => a,fun _ _ a => a⟩
    exact enqueue (keep.thenCode second) _ _ _

/-- An actual call through the installed Promise.prototype.then function.
All required operations, including default species, the constructor call
and both callback captures, are derived from the heap. -/
theorem standard_then (live : Installed r h i) (cell : h.objects o = some (plain r s))
    (first : Code r h yes y) (second : Code r h no n)
    (clear : Clear ⟨h,k⟩) (free : vacant h j) :
    let f := afterThen r h i k j s o yes no
    Runs (ecmaDispatch caller opts) h
      (call (.object ⟨i+11⟩) (.object o) [.object yes,.object no]) f (.ok (.object (capAt k).promise)) ∧
      f.objects o = some (attached r s (capAt k) yes no) ∧
      Observed h f s (some (capAt k)) (some ⟨yes,none⟩) (some ⟨no,none⟩) ∧
      (∀ q c, q ≠ o → h.objects q = some c → f.objects q = some c) ∧
      (∀ id p, h.promiseRecords id = some p → f.promiseRecords id = some p) := by
  intro f
  let δ := ecmaDispatch caller opts
  let inside := entered r ⟨i+11⟩ h
  let made := finish r inside k j
  let start := staged r made s (capAt k) o yes no
  let last := start.set o (attached r s (capAt k) yes no)
  have enter : Extends h inside := ⟨fun _ _ a => a,fun _ _ a => a⟩
  have insideLive := enter.installed live
  obtain ⟨new,keep,_⟩ := factory (caller := caller) (opts := opts) insideLive clear free
  have same := enter.trans keep
  have a := same.thenCode first
  have b := same.thenCode second
  have step : Rejections.Installed δ r o made last (plain r s) ⟨s,false⟩
      (some (capAt k)) (some ⟨yes,none⟩) (some ⟨no,none⟩) (.object (capAt k).promise) :=
    ⟨start,stage a b _ _ _,rfl,rfl⟩
  have run : Runs δ inside (PromiseFn.thenDo r (.object o) (.object yes) (.object no))
      last (.ok (.object (capAt k).promise)) :=
    snapshot.mpr ⟨made,⟨s,false⟩,capAt k,_,_,
      ⟨_,inside,r.promiseConstructor,made,made,cell,rfl,choose insideLive cell,new,
        callback a,callback b⟩,⟨_,same.1 _ _ cell,rfl,step⟩⟩
  have code : Code r h ⟨i+11⟩ (.promiseMethod .thenDo) := live.code (.head _)
  have later : Extends made start := by
    cases s <;> exact ⟨fun _ _ a => a,fun _ _ a => a⟩
  have stable := same.trans later
  refine ⟨(code.call_iff _ _).mpr (active_normal.mpr ⟨last,run,rfl⟩),
    Heap.get_set _ _ _,?_,fun _ _ ne found =>
      (Heap.get_other _ _ _ _ ne).trans (stable.1 _ _ found),stable.2⟩
  obtain ⟨prefixKept,fy,ry,pend,done⟩ := observed step
  exact ⟨prefixKept,fy,ry,pend,done⟩

end Ecma262.Runtime.PromiseAudit.States
