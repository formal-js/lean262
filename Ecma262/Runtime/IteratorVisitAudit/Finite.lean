module

public import Ecma262.Runtime.IteratorVisitAudit.Effects
public import Ecma262.Runtime.RegExpMatchAudit.Stack

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit.Finite
open ReferenceRecords
open ArrayFrom.Closing (Identity record)
open RegExpMatchAudit.Stack (Top popped reduced Pop)
open WeakConstructors (Entry enter)
open DestructuringAudit.Fresh (data)
open StandardConstructors.Generic (sized readOwn)
open ArgumentAudit (stepValue nextObject)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1100000

abbrev Predicate (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn .numberIsNaN (lit "isNaN") 1 false

/-- A plain iterator borrowing Array.prototype.pop as next. The exec
alias is unused by the iterator and lets us reuse the stack pop proof.
The two entries are distinct result objects, consumed right-to-left. -/
def pair (pop id value done : ObjectId) : Cell :=
  let c := sized 2 true
  let a := (c.base.put (key "exec") (data (.object pop))).put (key "next") (data (.object pop))
  let b := a.put (key "return") (data (.object id))
  {c with base := (b.put (key "0") (data (.object done))).put (key "1") (data (.object value))}

def item : Cell :=
  {base := ((Ordinary.create none).put (key "done") (data (.boolean false))).put
    (key "value") (data (.number .nan))}

def endItem : Cell := {base := (Ordinary.create none).put (key "done") (data (.boolean true))}

structure Input (r : Realm) (h : Heap) (o pop id value done fn : ObjectId) : Prop where
  live : h.objects o = some (pair pop id value done)
  first : h.objects value = some item
  last : h.objects done = some endItem
  next : Pop r h pop
  returnFn : Identity r h id
  callback : Predicate r h fn

def afterOne (h : Heap) (o pop id value done : ObjectId) :=
  popped h o (pair pop id value done) (key "1") 1

def afterTwo (h : Heap) (o pop id value done : ObjectId) :=
  popped (afterOne h o pop id value done) o
    (reduced (pair pop id value done) (key "1") 1) (key "0") 0

variable {r : Realm} {h : Heap} {o pop id value done fn : ObjectId}

theorem Input.entered (p : Input r h o pop id value done fn) (method : ObjectId) :
    Input r (enter h r method) o pop id value done fn :=
  ⟨p.live,p.first,p.last,p.next.after rfl,p.returnFn.after rfl,p.callback.after rfl⟩

theorem Input.distinct (p : Input r h o pop id value done fn)
    {code name arity ctor object} (entry : Entry r h object code name arity ctor) : object ≠ o := by
  obtain ⟨_,found,_,tag,_⟩ := entry.live
  rintro rfl
  rw [p.live] at found
  cases found; contradiction

theorem kept {x : ObjectId} (ne : x ≠ o) :
    (afterOne h o pop id value done).objects x = h.objects x := by
  simp only [afterOne,popped,Heap.get_other _ _ _ _ ne]

theorem Input.started (p : Input r h o pop id value done fn) :
    start (ecmaDispatch r) r (.object o) (.object fn) h h (.ok (record o pop true)) := by
  have get : Runs (ecmaDispatch r) h (Runtime.get o (key "next")) h (.ok (.object pop)) :=
    readOwn (w := true) (e := true) (config := true) p.live rfl rfl rfl
  refine start_ok.mpr ⟨o,_,rfl,?_,Conventions.method_iff.mp get,rfl⟩
  rw [Identity.checked p.callback]; exact ⟨rfl,rfl⟩

theorem Input.yield (p : Input r h o pop id value done fn) :
    stepValue (ecmaDispatch r) r (record o pop true) h (afterOne h o pop id value done)
      (.ok (some (.number .nan))) := by
  let a := afterOne h o pop id value done
  have top : Top (pair pop id value done) pop 1 (key "1") (.object value) :=
    ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,ArrayCallbacks.Sparse.keyOne⟩
  have ne : value ≠ o := by
    rintro rfl
    have eq := Option.some.inj (p.first.symm.trans p.live)
    have bad := congrArg (fun c => c.base.own lengthKey) eq
    change none = some _ at bad; contradiction
  have live : a.objects value = some item := (kept ne).trans p.first
  have taken : dispatchCall (ecmaDispatch r) (.object pop) (.object o) [] h a (.ok (.object value)) := by
    rw [←run_call]; exact top.call p.next p.live _
  have get : Runs (ecmaDispatch r) a (Runtime.get value (key "done")) a (.ok (.boolean false)) :=
    readOwn (w := true) (e := true) (config := true) live rfl rfl rfl
  have val : Runs (ecmaDispatch r) a (Runtime.get value (key "value")) a (.ok (.number .nan)) :=
    readOwn (w := true) (e := true) (config := true) live rfl rfl rfl
  have next : nextObject (ecmaDispatch r) (record o pop true) none h a (.ok value) :=
    .inl ⟨_,_,taken,rfl,rfl⟩
  have test : ArgumentAudit.completed (ecmaDispatch r) r value a a (.ok false) :=
    .inl ⟨_,_,Conventions.method_iff.mp get,rfl,rfl⟩
  exact .inl ⟨_,some value,.inl ⟨_,_,next,.inl ⟨_,_,test,rfl,rfl⟩⟩,
    .inl ⟨_,_,Conventions.method_iff.mp val,rfl,rfl⟩⟩

theorem Input.exhaust (p : Input r h o pop id value done fn) :
    stepValue (ecmaDispatch r) r (record o pop true) (afterOne h o pop id value done)
      (afterTwo h o pop id value done) (.ok none) := by
  let a := afterOne h o pop id value done
  let b := afterTwo h o pop id value done
  let c := reduced (pair pop id value done) (key "1") 1
  have top : Top c pop 0 (key "0") (.object done) :=
    ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,StandardConstructors.Generic.zeroKey⟩
  have ne : done ≠ o := by
    rintro rfl
    have eq := Option.some.inj (p.last.symm.trans p.live)
    have bad := congrArg (fun c => c.base.own lengthKey) eq
    change none = some _ at bad; contradiction
  have live : b.objects done = some endItem := by
    simp only [b,afterTwo,popped,Heap.get_other _ _ _ _ ne,kept ne,p.last]
  have nextAt : Pop r a pop := p.next.after (kept (p.distinct p.next))
  have taken : dispatchCall (ecmaDispatch r) (.object pop) (.object o) [] a b (.ok (.object done)) := by
    rw [←run_call]; exact top.call nextAt (Heap.get_set ..) _
  have get : Runs (ecmaDispatch r) b (Runtime.get done (key "done")) b (.ok (.boolean true)) :=
    readOwn (w := true) (e := true) (config := true) live rfl rfl rfl
  have next : nextObject (ecmaDispatch r) (record o pop true) none a b (.ok done) :=
    .inl ⟨_,_,taken,rfl,rfl⟩
  have test : ArgumentAudit.completed (ecmaDispatch r) r done b b (.ok true) :=
    .inl ⟨_,_,Conventions.method_iff.mp get,rfl,rfl⟩
  exact .inl ⟨_,none,.inl ⟨_,_,next,.inl ⟨_,_,test,rfl,rfl⟩⟩,rfl,rfl⟩

theorem Input.closed (p : Input r h o pop id value done fn) :
    let a := afterOne h o pop id value done
    DestructuringAudit.cleanup (ecmaDispatch r) (record o pop true) a a (.ok (some (.object o))) := by
  intro a
  have atObj : a.objects o = some (reduced (pair pop id value done) (key "1") 1) := Heap.get_set ..
  have get : Runs (ecmaDispatch r) a (Runtime.get o (key "return")) a (.ok (.object id)) :=
    readOwn (w := true) (e := true) (config := true) atObj rfl rfl rfl
  have entry : Identity r a id := p.returnFn.after (kept (p.distinct p.returnFn))
  obtain ⟨c,found,_,_,yes,_⟩ := entry.live
  have method : DestructuringAudit.returnMethod (ecmaDispatch r) (record o pop true)
      a a (.ok (some id)) := by
    refine .inl ⟨_,_,Conventions.method_iff.mp get,.inl ⟨_,_,⟨_,found,rfl,rfl⟩,?_⟩⟩
    simp only [yes,ite_true]; exact ⟨rfl,rfl⟩
  exact .inl ⟨_,_,method,.inl ⟨_,_,ArrayFrom.Closing.identity_effect entry o,rfl,rfl⟩⟩

theorem Input.test (p : Input r h o pop id value done fn) (x : Value) (tail : List Value) :
    let a := afterOne h o pop id value done
    dispatchCall (ecmaDispatch r) (.object fn) .undefined (x :: tail) a a (.ok (.boolean (numberIsNaN x))) := by
  intro a
  have pred : Predicate r a fn := p.callback.after (kept (p.distinct p.callback))
  rw [←run_call,run,pred.call_iff]
  have act : Runs (ecmaDispatch r) (enter a r fn) (.done (Value.boolean (numberIsNaN x)))
      (enter a r fn) (.ok (.boolean (numberIsNaN x))) := .done
  exact withContext_restores _ a (enter a r fn) _ _ _ (act.expose_normal r)

end Ecma262.Runtime.IteratorVisitAudit.Finite
