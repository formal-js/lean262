module

public import Ecma262.Runtime.ArrayFrom.Holes
public import Ecma262.Runtime.ReflectAuditOrder

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open WeakConstructors (Entry enter)
open StandardConstructors.Generic (readOwn blank)
open DestructuringAudit.Fresh (data)
open ReflectAudit (plain)
open ReflectAudit.Order (Pop mark pop_call)
open ArgumentAudit (syncMethod iteratorFrom nextObject stepObject completed stepValue)

namespace Closing
variable {identity pop : ObjectId} {works : Bool}

abbrev Identity (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn .iteratorIdentity (lit "[Symbol.iterator]") 0 false

def self (r : Realm) (identity pop : ObjectId) (works : Bool) :=
  let a := (Ordinary.create none).put (.sym r.iteratorSymbol) (data (.object identity))
  let b := a.put (key "next") (data (if works then .object identity else .undefined))
  let c := b.put (key "done") (data (.boolean false))
  let d := c.put (key "value") (data .null)
  d.put (key "return") (data (.object pop))

def record (o identity : ObjectId) (works : Bool) : IteratorRecord :=
  {iterator := o,nextMethod := if works then .object identity else .undefined}

theorem identity_call (entry : Identity r h identity) (o : ObjectId) :
    Runs (ecmaDispatch r) h (call (.object identity) (.object o)) h (.ok (.object o)) := by
  apply entry.call_iff.mpr
  have act : Runs (ecmaDispatch r) (enter h r identity) (.done (Value.object o))
      (enter h r identity) (.ok (.object o)) := .done
  exact withContext_restores _ h (enter h r identity) _ _ _ (act.expose_normal r)

theorem identity_effect (entry : Identity r h identity) (o : ObjectId) :
    dispatchCall (ecmaDispatch r) (.object identity) (.object o) [] h h (.ok (.object o)) := by
  rw [← run_call]
  exact identity_call entry o

theorem lookup (entry : Identity r h identity)
    (found : h.objects o = some (plain (self r identity pop works))) :
    syncMethod (ecmaDispatch r) r (.object o) h h (.ok (some identity)) := by
  have read : Runs (ecmaDispatch r) h (get o (.sym r.iteratorSymbol)) h (.ok (.object identity)) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl (by
      simp [plain,self,Ordinary.put,key,data])
  obtain ⟨c,live,_,_,yes,_⟩ := entry.live
  refine .inl ⟨_,o,⟨rfl,rfl⟩,.inl
    ⟨_,.object identity,Conventions.method_iff.mp read,.inl ⟨_,c,⟨_,live,rfl,rfl⟩,?_⟩⟩⟩
  simp only [yes,ite_true]
  exact ⟨rfl,rfl⟩

theorem obtainRecord (entry : Identity r h identity)
    (found : h.objects o = some (plain (self r identity pop works))) :
    iteratorFrom (ecmaDispatch r) (.object o) identity h h (.ok (record o identity works)) := by
  have read : Runs (ecmaDispatch r) h (get o (key "next")) h
      (.ok (if works then .object identity else .undefined)) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl rfl
  exact .inl ⟨_,_,identity_effect entry o,.inl ⟨_,o,⟨rfl,rfl⟩,.inl
    ⟨_,_,Conventions.method_iff.mp read,rfl,rfl⟩⟩⟩

theorem yielded (entry : Identity r h identity)
    (found : h.objects o = some (plain (self r identity pop true))) :
    stepValue (ecmaDispatch r) r (record o identity true) h h (.ok (some .null)) := by
  have done : Runs (ecmaDispatch r) h (get o (key "done")) h (.ok (.boolean false)) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl rfl
  have val : Runs (ecmaDispatch r) h (get o (key "value")) h (.ok .null) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl rfl
  have next : nextObject (ecmaDispatch r) (record o identity true) none h h (.ok o) :=
    .inl ⟨_,_,identity_effect entry o,rfl,rfl⟩
  have check : ArgumentAudit.completed (ecmaDispatch r) r o h h (.ok false) :=
    .inl ⟨_,.boolean false,Conventions.method_iff.mp done,rfl,rfl⟩
  exact .inl ⟨_,some o,.inl ⟨_,_,next,.inl ⟨_,false,check,rfl,rfl⟩⟩,.inl
    ⟨_,.null,Conventions.method_iff.mp val,rfl,rfl⟩⟩

def afterError (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

/-- Pop called as the mapper receives undefined as its receiver, and
therefore throws on its first ToObject. -/
theorem throws (entry : Pop r h pop) (free : h.objects err = none) :
    mapped (ecmaDispatch r) (.object pop) .undefined .null 0 h (afterError r h err)
      (.error (.thrown (.object err))) := by
  simp only [mapped,reduceCtorEq,ite_false]
  rw [← run_call]
  apply (WeakConstructors.Entry.call_iff entry).mpr
  have act : Runs (ecmaDispatch r) (enter h r pop) (ArrayFn.pop r .undefined)
      (enter h r pop) (.error (.fault .typeError)) := .done
  exact withContext_restores _ h _ _ _ _ (act.expose_fault r (o := err) free)

/-- The same function as iterator.return has the iterator as receiver.
Its ordinary Set creates a length property, and its primitive result
cannot replace the pending error. -/
theorem cleanup (entry : Pop r h pop)
    (found : h.objects o = some (plain (self r identity pop true))) :
    Runs (ecmaDispatch r) h (ZipAudit.closing r (record o identity true))
      (h.set o (mark (self r identity pop true))) (.ok (some .undefined)) := by
  have read : Runs (ecmaDispatch r) h (get o (key "return")) h (.ok (.object pop)) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl rfl
  have lookup : Runs (ecmaDispatch r) h (getMethod r (.object o) (key "return")) h (.ok (some pop)) := by
    have val : Runs (ecmaDispatch r) h (getV r (.object o) (key "return")) h (.ok (.object pop)) := read
    obtain ⟨_,live,_,_,yes,_⟩ := entry.live
    apply Runs.bind_normal val
    refine .step (.read live) ?_
    simp only [Program.bind,yes]
    exact .done
  apply Runs.bind_normal lookup
  exact Runs.bind_normal (k := fun x => .done (some x))
    (pop_call entry found rfl rfl rfl []) .done

def endHeap (r : Realm) (h : Heap) (t err o identity pop : ObjectId) (works : Bool) :=
  let failed := afterError r (h.set t (blank r 0)) err
  if works then failed.set o (mark (self r identity pop true)) else failed

theorem call (ins : Installed r h) (ident : Identity r h identity) (entry : Pop r h pop)
    (found : h.objects o = some (plain (self r identity pop works)))
    (room : h.objects t = none) (free : h.objects err = none) (diff : err ≠ t) :
    Runs (ecmaDispatch r) h
      (publicCall r (lit "from") .undefined [.object o,.object pop])
      (endHeap r h t err o identity pop works) (.error (.thrown (.object err))) := by
  obtain ⟨fn,link⟩ := ins.methods .fromItems
  let inside := enter h r fn
  let allocated := inside.set t (blank r 0)
  let failed := afterError r allocated err
  let record' := record o identity works
  let a : Source := ⟨r,t,record',.object pop,.undefined⟩
  have i0 : Identity r inside identity := ident.after rfl
  have p0 : Pop r inside pop := WeakConstructors.Entry.after entry rfl
  have apart : o ≠ t := by rintro rfl; rw [found] at room; contradiction
  have live : allocated.objects o = some (plain (self r identity pop works)) :=
    (Heap.get_other inside t o _ apart).trans found
  have i1 : Identity r allocated identity := i0.after (Heap.get_other _ _ _ _ (i0.fresh_ne room))
  have p1 : Pop r allocated pop := WeakConstructors.Entry.after p0
    (Heap.get_other _ _ _ _ (WeakConstructors.Entry.fresh_ne entry room))
  have space : allocated.objects err = none := (Heap.get_other inside t err _ diff).trans free
  have valid : validate (.object pop) inside inside (.ok ()) := by
    obtain ⟨cell,atPop,_,_,ok,_⟩ := p0.live
    exact .inl ⟨_,true,.inl ⟨_,cell,⟨_,atPop,rfl,rfl⟩,rfl,congrArg Except.ok ok.symm⟩,rfl,rfl⟩
  have tgt : target (ecmaDispatch r) r .undefined none inside allocated (.ok t) :=
    .inl ⟨_,false,⟨rfl,rfl⟩,t,room,rfl,rfl⟩
  have route {last : Heap} {error : Abrupt}
      (step : turn (ecmaDispatch r) a 0 allocated last (.error error)) :
      fromItems (ecmaDispatch r) r .undefined (.object o) (.object pop) .undefined
        inside last (.error error) :=
    .inl ⟨_,_,valid,.inl ⟨_,_,lookup i0 found,.inl ⟨_,_,tgt,.inl
      ⟨_,_,obtainRecord i1 live,Drain.failed step⟩⟩⟩⟩
  apply (ins.fromItems link).mpr
  cases works
  · have bad : stepValue (ecmaDispatch r) r (record o identity false)
        allocated allocated (.error (.fault .typeError)) :=
      .inr ⟨_,.inr ⟨_,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨allocated,failed,.fault .typeError,
      route ((failed_iff (by decide)).mpr ⟨_,ArrayCallbacks.Sparse.zero,.inl bad⟩),
      ⟨err,space,rfl,rfl⟩,rfl⟩
  · have sep : o ≠ err := by rintro rfl; rw [found] at free; contradiction
    have current : failed.objects o = some (plain (self r identity pop true)) :=
      (Heap.get_other _ _ _ _ sep).trans live
    have p2 : Pop r failed pop := WeakConstructors.Entry.after p1
      (Heap.get_other _ _ _ _ (WeakConstructors.Entry.fresh_ne p1 space))
    let last := failed.set o (mark (self r identity pop true))
    have step : turn (ecmaDispatch r) a 0 allocated last (.error (.thrown (.object err))) := by
      refine (failed_iff (by decide)).mpr ⟨_,ArrayCallbacks.Sparse.zero,
        .inr (.inr ⟨_,_,yielded i1 live,?_⟩)⟩
      exact guarded_error.mpr ⟨failed,.thrown (.object err),failed,.thrown (.object err),
        put_error.mpr (.inl (throws p1 space)),⟨rfl,rfl⟩,
        close_throw.mpr ⟨⟨_,cleanup p2 current⟩,rfl⟩⟩
    exact ⟨last,last,.thrown (.object err),route step,⟨rfl,rfl⟩,rfl⟩

theorem marker (found : h.objects o = some (plain (self r identity pop works)))
    (room : h.objects t = none) (free : h.objects err = none) :
    StandardObjects.own (endHeap r h t err o identity pop works) o lengthKey =
      if works then some (data (.number .zero)) else none := by
  have ne : o ≠ t := by rintro rfl; rw [found] at room; contradiction
  have sep : o ≠ err := by rintro rfl; rw [found] at free; contradiction
  cases works <;>
    simp only [StandardObjects.own,endHeap,afterError,ite_true,Bool.false_eq_true,ite_false,
      Heap.get_set,Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ sep,found] <;> rfl

end Closing
end Ecma262.Runtime.ArrayFrom
