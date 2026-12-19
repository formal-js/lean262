import Ecma262.Runtime.ObjectGrouping
import Ecma262.Runtime.ArrayFrom.Closing

namespace Checks.ObjectGrouping
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ObjectGrouping
open ReferenceRecords
open WeakConstructors (Entry enter)
open ReflectAudit (plain)
open ReflectAudit.Order (Pop mark)
open ArrayFrom.Closing (Identity self record lookup obtainRecord yielded afterError cleanup throws)
open DestructuringAudit.Fresh (data)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o identity pop err t fn : ObjectId}

/-- Non-adjacent repeats retain their stable order. A Symbol never
merges with any string including "__proto__". -/
theorem repeated (s : SymbolId) (a b c d : Value) :
    batch [] [(key "__proto__",a),(.sym s,b),(key "__proto__",c),(.sym s,d)] =
      [(key "__proto__",[a,c]),(.sym s,[b,d])] := by
  simp [batch,addToGroup,key]

/-- Calling the real length-2 anonymous adder twice with different
receivers targets the captured object. Replacing "__proto__" does not
change the prototype, call an inherited setter or add a second key. -/
theorem duplicate (diff : fn ≠ t) (x y : Value) (h : Heap) (r : Realm) :
    let k := key "__proto__"
    let init := Entries.start r h t fn
    let a := put (Entries.targetCell r) k x
    let first := init.set t a
    let last := first.set t (put a k y)
    Runs (ecmaDispatch r) init (call (.object fn) .undefined [keyValue k,x])
        first (.ok .undefined) ∧
    Runs (ecmaDispatch r) first (call (.object fn) .null [keyValue k,y])
        last (.ok .undefined) ∧
    StandardObjects.own last t k = some (data y) ∧
    (last.objects t).map (fun c => c.base.order) = some [k] ∧
    (last.objects t).bind (fun c => c.base.prototype) = some r.objectProto := by
  intro k init a first last
  have entry : Entries.Adder r init fn t := Entries.adder ..
  have live : init.objects t = some (Entries.targetCell r) :=
    (Entries.other diff.symm).trans (Heap.get_set ..)
  have after : Entries.Adder r first fn t := entry.after (Heap.get_other _ _ _ _ diff)
  refine ⟨Entries.direct entry (Plain.empty _) live k x _,
    Entries.direct after ((Plain.empty _).put_data k x) (Heap.get_set ..) k y _,?_⟩
  simp only [StandardObjects.own,last,Heap.get_set,Option.map_some,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

/-- The first argument fails the coercibility check even when the
callback references an absent object, whose lookup could not complete. -/
theorem null_first (ins : ObjectPublic.Installed r h) (free : h.objects err = none) (cb : Value) :
    Runs (ecmaDispatch r) h (ObjectPublic.publicCall r (.ctor .groupBy) .null [.null,cb])
      (afterError r h err) (.error (.thrown (.object err))) := by
  obtain ⟨fn,_,eq⟩ := public_group (initial := r) (opts := {}) (host := {}) (policy := none)
    ins .null [.null,cb]
  apply (eq _ _).mpr
  exact ⟨enter h r fn,afterError r (enter h r fn) err,.fault .typeError,
    .inr ⟨_,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩,rfl⟩,⟨err,free,rfl,rfl⟩,rfl⟩

/-- Pop is both the callback and the return method. With receiver
undefined it throws, then with receiver o it creates length 0. The
cleanup method's primitive result does not replace the first throw. -/
theorem public_cleanup (ins : ObjectPublic.Installed r h) (ident : Identity r h identity)
    (entry : Pop r h pop) (found : h.objects o = some (plain (self r identity pop true)))
    (free : h.objects err = none) :
    let last := (afterError r h err).set o (mark (self r identity pop true))
    Runs (ecmaDispatch r) h (ObjectPublic.publicCall r (.ctor .groupBy) .undefined
      [.object o,.object pop]) last (.error (.thrown (.object err))) ∧
    StandardObjects.own last o lengthKey = some (data (.number .zero)) := by
  intro last
  refine ⟨?_,by simp only [last,StandardObjects.own,Heap.get_set,Option.bind_some]; rfl⟩
  obtain ⟨fn,_,eq⟩ := public_group (initial := r) (opts := {}) (host := {}) (policy := none)
    ins .undefined [.object o,.object pop]
  let inside := enter h r fn
  let failed := afterError r inside err
  let finish := failed.set o (mark (self r identity pop true))
  have i : Identity r inside identity := ident.after rfl
  have p : Pop r inside pop := Entry.after entry rfl
  have sep : o ≠ err := by rintro rfl; rw [found] at free; contradiction
  have live : failed.objects o = some (plain (self r identity pop true)) :=
    (Heap.get_other inside err _ _ sep).trans found
  have p' : Pop r failed pop := Entry.after p (Heap.get_other _ _ _ _ (Entry.fresh_ne entry free))
  have step : turn (ecmaDispatch r) r (record o identity true) (.object pop) (0,[]) inside
      finish (.error (.thrown (.object err))) := by
    refine (failed_iff (by decide)).mpr (.inr ⟨_,_,yielded i found,?_⟩)
    exact ArrayFrom.guarded_error.mpr ⟨failed,.thrown (.object err),failed,.thrown (.object err),
      classify_error.mpr (.inl (throws p free)),⟨rfl,rfl⟩,
      ArrayFrom.close_throw.mpr ⟨⟨_,cleanup p' live⟩,rfl⟩⟩
  have callable : slot Cell.callable (.object pop) inside inside (.ok true) := by
    obtain ⟨cell,atPop,_,_,ok,_⟩ := p.live
    exact .inl ⟨_,cell,⟨_,atPop,rfl,rfl⟩,rfl,congrArg Except.ok ok.symm⟩
  apply (eq _ _).mpr
  have sync : ArgumentAudit.sync (ecmaDispatch r) r (.object o) inside inside
      (.ok (record o identity true)) :=
    .inl ⟨_,some identity,lookup i found,obtainRecord i found⟩
  exact ⟨finish,finish,.thrown (.object err),
    .inr ⟨_,.inl ⟨_,(),⟨rfl,rfl⟩,.inl ⟨_,true,callable,.inl ⟨_,_,sync,Drain.failed step⟩⟩⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩

/-- A non-object entry causes a fresh TypeError after both allocations.
The iterator's return method changes the receiver before the caller
observes the error. No entry writes were performed. -/
theorem public_bad_entry (ins : ObjectPublic.Installed r h) (ident : Identity r h identity)
    (entry : Pop r h pop) (found : h.objects o = some (plain (self r identity pop true)))
    (target : h.objects t = none) (functionFree : h.objects fn = none) (free : h.objects err = none)
    (ft : fn ≠ t) (et : err ≠ t) (ef : err ≠ fn) :
    let init := Entries.start r h t fn
    let last := (afterError r init err).set o (mark (self r identity pop true))
    Runs (ecmaDispatch r) h (ObjectPublic.publicCall r (.ctor .fromEntries) .null
      [.object o]) last (.error (.thrown (.object err))) ∧
    StandardObjects.own last o lengthKey = some (data (.number .zero)) ∧
    last.objects t = some (Entries.targetCell r) ∧ Entries.Adder r last fn t := by
  intro init last
  obtain ⟨method,link⟩ := ins.methods (.ctor .fromEntries) rfl
  let inside := enter h r method
  let allocated := Entries.start r inside t fn
  let failed := afterError r allocated err
  let finish := failed.set o (mark (self r identity pop true))
  have frame (j : ObjectId) (jt : j ≠ t) (jf : j ≠ fn) :
      allocated.objects j = h.objects j :=
    (Entries.other jf).trans (Heap.get_other inside _ _ _ jt)
  have ot : o ≠ t := by rintro rfl; rw [found] at target; contradiction
  have ofn : o ≠ fn := by rintro rfl; rw [found] at functionFree; contradiction
  have oe : o ≠ err := by rintro rfl; rw [found] at free; contradiction
  have room := (frame err et ef).trans free
  have live := (frame o ot ofn).trans found
  have live' : failed.objects o = some (plain (self r identity pop true)) :=
    (Heap.get_other _ _ _ _ oe).trans live
  have i : Identity r allocated identity :=
    ident.after (frame _ (ident.fresh_ne target) (ident.fresh_ne functionFree))
  have p : Pop r failed pop := Entry.after entry
    ((Heap.get_other _ _ _ _ (Entry.fresh_ne entry free)).trans
      (frame _ (Entry.fresh_ne entry target) (Entry.fresh_ne entry functionFree)))
  have step : Entries.turn (ecmaDispatch r) r (record o identity true) t (.object fn)
      () allocated finish (.error (.thrown (.object err))) := by
    refine Entries.failed_iff.mpr (.inr ⟨_,_,yielded i live,?_⟩)
    exact ArrayFrom.guarded_error.mpr
      ⟨allocated,.fault .typeError,failed,.thrown (.object err),
        Entries.entry_error.mpr (.inl ⟨rfl,rfl⟩),⟨err,room,rfl,rfl⟩,
        ArrayFrom.close_throw.mpr ⟨⟨_,cleanup p live'⟩,rfl⟩⟩
  have sync : ArgumentAudit.sync (ecmaDispatch r) r (.object o) allocated allocated
      (.ok (record o identity true)) :=
    .inl ⟨_,some identity,lookup i live,obtainRecord i live⟩
  have targetLive : allocated.objects t = some (Entries.targetCell r) :=
    (Entries.other ft.symm).trans (Heap.get_set ..)
  have adder : Entries.Adder r allocated fn t := Entries.adder ..
  have ran : Runs (ecmaDispatch r) inside (fromEntries r (.object o))
      finish (.error (.thrown (.object err))) :=
    (Entries.started (fun e => by cases e) (fun e => by cases e)).mpr
      ⟨t,fn,target,functionFree,ft,targetLive,adder,
        .inr ⟨_,.inl ⟨_,_,sync,Drain.failed step⟩,rfl⟩⟩
  refine ⟨?_,by simp only [last,StandardObjects.own,Heap.get_set,Option.bind_some]; rfl,?_,?_⟩
  · apply (ObjectPublic.observed ins link (sem := run (ecmaDispatch r) (fromEntries r (.object o)))
      (recv := .null) (args := [.object o]) rfl).mpr
    exact ⟨finish,finish,.thrown (.object err),ran,⟨rfl,rfl⟩,rfl⟩
  · exact (Heap.get_other _ _ _ _ ot.symm).trans ((Heap.get_other _ _ _ _ et.symm).trans targetLive)
  · exact adder.after ((Heap.get_other _ _ _ _ ofn.symm).trans (Heap.get_other _ _ _ _ ef.symm))

/-- When a public-result trace converted these three entries, the
duplicate spelling retains its insertion position while the later
value replaces the earlier one. -/
theorem last_value {last : Heap} {cell : Cell} (s : SymbolId) (a b c : Value)
    (result : Entries.Result r t last [(key "__proto__",a),(.sym s,b),(key "__proto__",c)] cell) :
    cell.base.order = [key "__proto__",.sym s] ∧
    cell.base.own (key "__proto__") = some (data c) ∧
    cell.base.own (.sym s) = some (data b) ∧ cell.base.prototype = some r.objectProto := by
  rw [result.order,result.fields,result.fields]
  refine ⟨?_,?_,?_,result.plain.parent⟩ <;>
    simp [order,includeKey,Entries.lastValue,key]

end Checks.ObjectGrouping
