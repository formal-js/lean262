import Ecma262.Runtime.CollectionInstances
import Ecma262.Runtime.ArrayCallbacks

namespace Checks.ArrayCallbacks
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ArrayCallbacks
open Flatten (Installed publicCall)
open StandardConstructors.Generic (sized size asReceiver)
open ArrayInstances (lengthProp)
open DestructuringAudit.Fresh (data)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o arg t err : ObjectId}

/-- No callback identity assumption. The installed includes method runs
twice in independent executions on the same sparse input. -/
theorem sparse (ins : Installed r h) (found : h.objects o = some Sparse.source)
    (free : h.objects t = none) :
    ∃ fn, let args := [Value.object fn,.object o]
          let mapped := Sparse.after r h t false
          let filtered := Sparse.after r h t true
          Runs (ecmaDispatch r) h (publicCall r (lit "map") (.object o) args)
            mapped (.ok (.object t)) ∧
          Runs (ecmaDispatch r) h (publicCall r (lit "filter") (.object o) args)
            filtered (.ok (.object t)) ∧
          StandardObjects.own mapped t lengthKey = some (lengthProp 2 true) ∧
          StandardObjects.own mapped t (key "0") = none ∧
          StandardObjects.own mapped t (key "1") = some (data (.boolean true)) ∧
          StandardObjects.own filtered t lengthKey = some (lengthProp 1 true) ∧
          StandardObjects.own filtered t (key "0") = some (data (.bigint 42)) ∧
          StandardObjects.own filtered t (key "1") = none := by
  obtain ⟨fn,_,entry⟩ := ArrayPublic.entry ins
    (by decide +kernel : (lit "includes",1,ArrayMethod.includes) ∈ arrayMethods)
  refine ⟨fn,Sparse.project_call ins found entry free false,
    Sparse.project_call ins found entry free true,?_⟩
  simp only [StandardObjects.own,Sparse.after,Heap.get_set,Option.bind_some]
  exact Sparse.properties r

theorem mutation (ins : Installed r h) (found : h.objects o = some (Mutation.pair true true)) :
    let last := Mutation.after h o true
    ∃ fn, Runs (ecmaDispatch r) h (publicCall r (lit "forEach") (.object o) [.object fn,.object o])
      last (.ok .undefined) ∧
      StandardObjects.own last o lengthKey = some (lengthProp 1 true) ∧
      StandardObjects.own last o (key "0") = some (data .null) ∧
      StandardObjects.own last o (key "1") = none := by
  obtain ⟨fn,_,entry⟩ := ArrayPublic.entry ins
    (by decide +kernel : (lit "pop",0,ArrayMethod.pop) ∈ arrayMethods)
  refine ⟨_,Mutation.forEach ins found entry,?_⟩
  simp only [StandardObjects.own,Mutation.after,Heap.get_set,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

theorem short (ins : Installed r h) (all : Bool)
    (found : h.objects o = some (Mutation.pair false true))
    (callbackArg : h.objects arg = some (Mutation.pair true (!all))) :
    let last := Mutation.after h arg (!all)
    ∃ fn, Runs (ecmaDispatch r) h (publicCall r (if all then lit "every" else lit "some")
      (.object o) [.object fn,.object arg]) last (.ok (.boolean (!all))) ∧
      StandardObjects.own last arg lengthKey = some (lengthProp 1 true) ∧
      StandardObjects.own last arg (key "0") = some (data .null) := by
  obtain ⟨fn,_,entry⟩ := ArrayPublic.entry ins
    (by decide +kernel : (lit "pop",0,ArrayMethod.pop) ∈ arrayMethods)
  refine ⟨fn,?_,?_⟩
  · cases all <;> exact Mutation.short ins _ found callbackArg entry
  · simp only [StandardObjects.own,Mutation.after,Heap.get_set,Option.bind_some]
    exact ⟨rfl,rfl⟩

theorem failure (ins : Installed r h) (found : h.objects o = some (Mutation.pair false true))
    (space : h.objects err = none) :
    let last := Mutation.failed r h o err true
    ∃ fn, Runs (ecmaDispatch r) h (publicCall r (lit "forEach") (.object o) [.object fn,.object o])
      last (.error (.thrown (.object err))) ∧
      StandardObjects.own last o lengthKey = some (lengthProp 2 false) ∧
      StandardObjects.own last o (key "1") = none ∧
      last.objects err = some (errorCell (r.errorProto (.native .typeError))) := by
  obtain ⟨fn,_,entry⟩ := ArrayPublic.entry ins
    (by decide +kernel : (lit "pop",0,ArrayMethod.pop) ∈ arrayMethods)
  refine ⟨_,Mutation.abrupt ins found entry space,?_⟩
  have ne : o ≠ err := by rintro rfl; rw [found] at space; contradiction
  simp only [StandardObjects.own,Mutation.failed,Heap.get_set,Heap.get_other _ _ _ _ ne,Option.bind_some]
  exact ⟨rfl,rfl,trivial⟩

theorem noCallback (ins : Installed r h) (found : h.objects o = some (sized 0 false))
    (space : h.objects err = none) (op : ArrayCallbacks.Method) :
    Runs (ecmaDispatch r) h (publicCall r op.label (.object o) [])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  noncallable (o := o) (len := 0) ins op
    (fun fn => asReceiver (h := WeakConstructors.enter h r fn)
      found rfl rfl (size 0 false).2.2.1 (by decide) r) rfl ⟨rfl,rfl⟩ space

/-- A foreign intrinsic Array constructor bypasses species lookup. The
proof uses no assumptions on the constructor's own species property. -/
def foreignSource (other : Realm) : Cell :=
  let c := ArrayInstances.initial other 0
  {c with base := c.base.put (key "constructor") (data (.object other.arrayConstructor))}

theorem foreignArray {other : Realm} {c : Cell}
    (ins : Installed r h) (different : other.identity ≠ r.identity)
    (found : h.objects o = some (foreignSource other)) (space : h.objects t = none)
    (ctor : h.objects other.arrayConstructor = some c) (owner : c.realm = some other)
    (enabled : c.constructor = true) (compact : Bool) :
    ∃ fn, Runs (ecmaDispatch r) h (publicCall r (Sparse.project compact).label (.object o) [.object fn])
      (h.set t (ArrayInstances.initial r 0)) (.ok (.object t)) := by
  obtain ⟨fn,_,entry⟩ := ArrayPublic.entry ins
    (by decide +kernel : (lit "pop",0,ArrayMethod.pop) ∈ arrayMethods)
  refine ⟨fn,ok ins (fun active => ?_) rfl⟩
  let inside := WeakConstructors.enter h r active
  have src : inside.objects o = some (foreignSource other) := found
  have receiver : Runs (ecmaDispatch r) inside (ArrayFn.receiver r (.object o)) inside (.ok (o,0)) := by
    have len : Runs (ecmaDispatch r) inside (get o lengthKey) inside (.ok (.number .zero)) := by
      refine .step (.invoke src (body := ordinaryGet o lengthKey (.object o)) rfl ?_) .done
      exact .step (.invoke src (body := .done (some (lengthProp 0 true))) rfl .done) .done
    have length : Runs (ecmaDispatch r) inside (lengthOfArrayLike r o) inside (.ok 0) := by
      apply Runs.bind_normal len
      have z : toLength r.options (.number .zero) = .done (.ofInt 0) := by
        rw [toLength,show toIntegerOrInfinity r.options (.number .zero) = .done (.finite 0) by rfl]
        rfl
      rw [z]
      change Runs _ _ (.done (Number.ofInt 0).intForBits.toNat) _ _
      rw [show (Number.ofInt 0).intForBits.toNat = 0 by decide +kernel]
      exact .done
    exact Runs.bind_normal (k := fun n => .done (o,n)) length .done
  have live : inside.objects other.arrayConstructor = some c := ctor
  have species : ArrayPublic.species (ecmaDispatch r) r o 0 inside
      (inside.set t (ArrayInstances.initial r 0)) (.ok t) := by
    have first : Runs (ecmaDispatch r) inside (isArray (.object o)) inside (.ok true) :=
      .step (.invoke src (body := .done true) rfl .done) .done
    have getCtor : Runs (ecmaDispatch r) inside (get o (key "constructor")) inside
        (.ok (.object other.arrayConstructor)) := by
      refine .step (.invoke src (body := ordinaryGet o (key "constructor") (.object o)) rfl ?_) .done
      exact .step (.invoke src (body := .done (some (data (.object other.arrayConstructor))))
        rfl .done) .done
    have normalized : ArrayPublic.Species.normalized (ecmaDispatch r) r (.object other.arrayConstructor)
        inside inside (.ok .undefined) := by
      refine .inl ⟨_,true,.inl ⟨_,c,⟨_,live,rfl,rfl⟩,rfl,congrArg Except.ok enabled.symm⟩,
        .inl ⟨_,other.arrayConstructor,⟨rfl,rfl⟩,
          .inl ⟨_,other,CollectionInstances.realm_of r other live owner,rfl,?_⟩⟩⟩
      rw [ite_eq_left ⟨different,rfl⟩]
    exact .inl ⟨_,true,Conventions.method_iff.mp first,.inl ⟨_,_,Conventions.method_iff.mp getCtor,
      .inl ⟨_,_,normalized,.inl ⟨_,.undefined,⟨rfl,rfl⟩,t,space,rfl,rfl⟩⟩⟩⟩
  refine start receiver (callback (entry.after (final := inside) rfl))
    (startHeap := inside.set t (ArrayInstances.initial r 0)) (mode := Sparse.mode compact t) ?_ ?_
  · cases compact <;> exact .inl ⟨_,_,species,rfl,rfl⟩
  · rw [scan]
    cases compact <;> exact ⟨rfl,rfl⟩

end Checks.ArrayCallbacks
