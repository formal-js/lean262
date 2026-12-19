module

public import Ecma262.Runtime.ErrorAudit.Aggregate
public import Ecma262.Runtime.ErrorAudit.Mutation
public import Ecma262.Runtime.ArrayFrom.Closing

@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open ReferenceRecords
open WeakConstructors (enter)
open ErrorFamilies (property initialization cause message errors)
open CollectionAbrupt (Published)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {o fn p : ObjectId} {c : Cell}
    {args : List Value} {δ : Dispatch} {k : ErrorKind} {v : Value} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

namespace Visit
open StandardConstructors.Generic (readOwn)
open ArrayFolds.Sparse (Pop)
open ArrayFrom.Closing (Identity)
open DestructuringAudit.Fresh (data)
open ArgumentAudit (sync syncMethod iteratorFrom nextObject stepValue)
open ArrayInstances (lengthProp)
open Mutation (Top changed returned other)
variable {id cb q err : ObjectId}

/-- A real iterator with the built-in iterator identity method. Both
next and return are Array.prototype.pop. The first pop yields the
iterator itself as an IteratorResult. The second pop returns null.
A third call to pop would remove index zero, exposing an erroneous
IteratorClose on abrupt IteratorStepValue. -/
def source (r : Realm) (q id cb : ObjectId) (v : Value) : Cell :=
  let a := (Ordinary.create none).put (.sym r.iteratorSymbol) (data (.object id))
  let b := a.put (key "next") (data (.object cb))
  let c := b.put (key "return") (data (.object cb))
  let d := c.put (key "done") (data (.boolean false))
  let e := d.put (key "value") (data v)
  let f := e.put lengthKey (lengthProp 3 true)
  let g := f.put (key "0") (data (.boolean true))
  let j := g.put (key "1") (data .null)
  {base := j.put (key "2") (data (.object q))}

def it (q cb : ObjectId) : IteratorRecord := {iterator := q,nextMethod := .object cb}

def one (r : Realm) (q id cb : ObjectId) (v : Value) :=
  changed (source r q id cb v) (key "2") 2

def two (r : Realm) (q id cb : ObjectId) (v : Value) :=
  changed (one r q id cb v) (key "1") 1

def first (r : Realm) (h : Heap) (q id cb : ObjectId) (v : Value) :=
  returned r h q cb (source r q id cb v) (key "2") 2

def second (r : Realm) (h : Heap) (q id cb : ObjectId) (v : Value) :=
  returned r (first r h q id cb v) q cb (one r q id cb v) (key "1") 1

theorem begin_iter (ident : Identity r h id)
    (found : h.objects q = some (source r q id cb v)) :
    sync dispatch r (.object q) h h (.ok (it q cb)) := by
  have read : Runs dispatch h (get q (.sym r.iteratorSymbol)) h (.ok (.object id)) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl (by
      simp [source,Ordinary.put,key,data,lengthKey])
  have next : Runs dispatch h (get q (key "next")) h (.ok (.object cb)) :=
    readOwn (w := true) (e := true) (config := true) found rfl rfl rfl
  have identity : dispatchCall dispatch (.object id) (.object q) [] h h (.ok (.object q)) := by
    rw [← run_call]
    apply ident.call_iff.mpr
    have act : Runs dispatch (enter h r id) (.done (Value.object q))
        (enter h r id) (.ok (.object q)) := .done
    exact withContext_restores _ h (enter h r id) _ _ _ (act.expose_normal r)
  obtain ⟨c,live,_,_,yes,_⟩ := ident.live
  have lookup : syncMethod dispatch r (.object q) h h (.ok (some id)) := by
    refine .inl ⟨_,q,⟨rfl,rfl⟩,.inl
      ⟨_,.object id,Conventions.method_iff.mp read,.inl ⟨_,c,⟨_,live,rfl,rfl⟩,?_⟩⟩⟩
    simp only [yes,ite_true]
    exact ⟨rfl,rfl⟩
  exact .inl ⟨h,some id,lookup,.inl ⟨h,_,identity,.inl ⟨h,q,⟨rfl,rfl⟩,.inl
    ⟨h,_,Conventions.method_iff.mp next,rfl,rfl⟩⟩⟩⟩

theorem next_pop {idx : Key} {i : Nat} (pop : Pop r h cb) (found : h.objects q = some c)
    (top : Top c idx i v) :
    dispatchCall dispatch (.object cb) (.object q) [] h (returned r h q cb c idx i)
      (.ok v) := by
  rw [← run_call,run,pop.call_iff,WeakConstructors.wrap,GlobalAudit.restored]
  exact ⟨_,BufferConstructors.exposed_ok.mpr (Mutation.pop (h := enter h r cb) found top),rfl⟩

theorem steps (pop : Pop r h cb) (found : h.objects q = some (source r q id cb v)) :
    stepValue dispatch r (it q cb) h (first r h q id cb v) (.ok (some v)) ∧
    stepValue dispatch r (it q cb) (first r h q id cb v) (second r h q id cb v)
      (.error (.fault .typeError)) := by
  have ne : cb ≠ q := by
    obtain ⟨_,seen,_,_,callable,_⟩ := pop.live
    rintro rfl; rw [found] at seen; cases seen; cases callable
  let a := first r h q id cb v
  have seen : a.objects q = some (one r q id cb v) := Heap.get_set ..
  have top : Top (source r q id cb v) (key "2") 2 (.object q) :=
    ⟨rfl,rfl,rfl,by decide,by decide +kernel,rfl,rfl⟩
  have secondTop : Top (one r q id cb v) (key "1") 1 .null :=
    ⟨rfl,rfl,rfl,by decide,by decide +kernel,rfl,rfl⟩
  have done : Runs dispatch a (get q (key "done")) a (.ok (.boolean false)) :=
    readOwn (w := true) (e := true) (config := true) seen rfl rfl rfl
  have val : Runs dispatch a (get q (key "value")) a (.ok v) :=
    readOwn (w := true) (e := true) (config := true) seen rfl rfl rfl
  have next : nextObject dispatch (it q cb) none h a (.ok q) :=
    .inl ⟨_,_,next_pop pop found top,rfl,rfl⟩
  have check : ArgumentAudit.completed dispatch r q a a (.ok false) :=
    .inl ⟨_,.boolean false,Conventions.method_iff.mp done,rfl,rfl⟩
  constructor
  · exact .inl ⟨_,some q,.inl ⟨_,_,next,.inl ⟨_,false,check,rfl,rfl⟩⟩,.inl
      ⟨_,v,Conventions.method_iff.mp val,rfl,rfl⟩⟩
  · apply followed_error.mpr; left
    apply followed_error.mpr; left
    exact .inl ⟨_,.null,next_pop (pop.after (other ne)) seen secondTop,rfl,rfl⟩

theorem invalid_result (ins : Installed r h) (ident : Identity r h id) (pop : Pop r h cb)
    (found : h.objects q = some (source r q id cb v)) (fresh : h.objects o = none)
    (free : h.objects err = none) (diff : err ≠ o) :
    ∃ z, Runs dispatch h (construct (r.errorConstructor .aggregate) [.object q]) z
      (.error (.thrown (.object err))) ∧ z.objects err = some (errorCell (r.errorProto (.native .typeError))) ∧
      z.objects o = some (errorCell (r.errorProto .aggregate)) ∧ z.objects q = some (two r q id cb v) ∧
      StandardObjects.own z q lengthKey = some (lengthProp 1 true) ∧
      StandardObjects.own z q (key "0") = some (data (.boolean true)) ∧
      StandardObjects.own z o (key "errors") = none ∧ z.contexts = h.contexts := by
  have ne : q ≠ o := by rintro rfl; rw [found] at fresh; cases fresh
  have neq : q ≠ err := by rintro rfl; rw [found] at free; cases free
  let start := newborn h r .aggregate o
  let after := second r start q id cb v
  let last := after.set err (errorCell (r.errorProto (.native .typeError)))
  let z := {last with contexts := h.contexts}
  have prior {x : ObjectId} (d : x ≠ o) : start.objects x = h.objects x :=
    Heap.get_other _ _ _ _ d
  have stable {x : ObjectId} (d : x ≠ q) : after.objects x = start.objects x :=
    (other d).trans (other d)
  have available := (stable (Ne.symm neq)).trans ((prior diff).trans free)
  have now := (prior ne).trans found
  have begun := begin_iter (initial := initial) (opts := opts) (host := host) (policy := policy)
    (ident.after (prior (ident.fresh_ne fresh))) now
  obtain ⟨yielded,bad⟩ := steps (initial := initial) (opts := opts) (host := host) (policy := policy)
    (pop.after (prior (pop.fresh_ne fresh))) now
  have seen : z.objects q = some (two r q id cb v) :=
    (Heap.get_other _ _ _ _ neq).trans (Heap.get_set ..)
  have obj : z.objects o = some (errorCell (r.errorProto .aggregate)) :=
    (Heap.get_other _ _ _ _ (Ne.symm diff)).trans ((stable (Ne.symm ne)).trans (Heap.get_set ..))
  refine ⟨z,?_,Heap.get_set ..,obj,seen,?_,?_,?_,rfl⟩
  · apply (Aggregate.failure_iff ins).mpr
    refine ⟨o,after,last,.fault .typeError,fresh,?_,⟨err,available,rfl,rfl⟩,rfl⟩
    exact .inr ⟨start,⟨rfl,rfl⟩,.inr ⟨start,⟨rfl,rfl⟩,.inr
      ⟨_,_,begun,[v],_,.cons yielded .nil,.inl bad⟩⟩⟩
  all_goals first | rw [StandardObjects.own,seen]; rfl | rw [StandardObjects.own,obj]; rfl

end Visit
end Ecma262.Runtime.ErrorAudit
