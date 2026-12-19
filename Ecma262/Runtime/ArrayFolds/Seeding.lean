module

public import Ecma262.Runtime.ArrayFolds.Mutation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFolds.Sparse
open StandardConstructors.Generic ReferenceRecords WeakConstructors Flatten
open ArrayFn (number)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {h : Heap} {o cb err : ObjectId} {initial r : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {v : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

private theorem one (found : h.objects o = some (inserted v)) :
    ArrayPublic.receiver dispatch r (.object o) h h (.ok (o,1)) ∧
    method dispatch o (.has (Runtime.key "0")) h h (.ok true) ∧
    RegExpReplaceAudit.readKey dispatch o (Runtime.key "0") h h (.ok v) := by
  refine ⟨?_,?_,?_⟩
  · rw [←ArrayPublic.run_receiver]
    exact asReceiver found rfl rfl (inserted_props v).1 (by decide) r
  · refine ⟨_,ordinaryHas o (Runtime.key "0"),found,rfl,?_⟩
    have own : Runs dispatch h (invoke o (.own (Runtime.key "0"))) h
        (.ok (some (DestructuringAudit.Fresh.data v))) := by
      refine .step (.invoke found (body := .done ((inserted v).base.own (Runtime.key "0")))
        rfl .done) ?_
      rw [(inserted_props v).2]
      exact .done
    simp only [ordinaryHas,hasOwnProperty,Bind.bind,Program.bind_assoc]
    apply Runs.bind_normal own
    exact .done
  · unfold RegExpReplaceAudit.readKey
    rw [←run_invoke]
    exact readOwn found rfl rfl (inserted_props v).2

/-- Starting without an accumulator, the sole present element *is* the
result, even when this element itself contains undefined. -/
theorem first_is_seed (ins : Flatten.Installed r h) (pop : Pop r h cb)
    (found : h.objects o = some (inserted v)) (d : Bool) :
    Runs dispatch h (publicCall r (Operation.reduce d).label (.object o) [.object cb]) h (.ok v) := by
  obtain ⟨fn,_,bridge⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins (.reduce d) (.object o) [.object cb]
  let start := enter h r fn
  obtain ⟨receiver,has,get⟩ := one (initial := initial) (opts := opts) (host := host)
    (policy := policy) (r := r) (h := start) (o := o) (v := v) found
  obtain ⟨f,live,_,_,callable,_⟩ := pop.live
  refine (bridge _ _).mpr ⟨start,success_iff.mpr
    ⟨o,1,start,cb,f,receiver,by decide,rfl,live,callable,?_⟩,rfl⟩
  change reduce dispatch o (.object cb) (indices d 1) none start start (.ok v)
  rw [show indices d 1 = [0] by cases d <;> rfl]
  have read : probe dispatch o 0 start start (.ok (some v)) :=
    probe_ok.mpr ⟨_,Ecma262.Index.zero_spelling,.inr ⟨_,_,has,get,rfl⟩⟩
  exact reduce_ok.mpr ⟨_,_,.cons read ⟨rfl,rfl⟩ .nil⟩

private theorem unbound_pop (pop : Pop r h cb) (fresh : h.objects err = none) (args : List Value) :
    dispatchCall dispatch (.object cb) .undefined args h
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  rw [←run_call,run,pop.call_iff,wrap,GlobalAudit.restored]
  let m := enter h r cb
  refine ⟨m.set err (errorCell (r.errorProto (.native .typeError))),?_,rfl⟩
  exact CollectionAbrupt.expose_error.mpr ⟨m,.fault .typeError,.done,err,fresh,rfl,rfl⟩

/-- With an explicit seed the same Pop callback is entered with undefined
this. Its TypeError is constructed in the callback and rethrown unchanged
by the outer method. Only one fresh identity is used. -/
theorem explicit_seed_calls (ins : Flatten.Installed r h) (pop : Pop r h cb)
    (found : h.objects o = some (inserted v)) (d : Bool) (seed : Value)
    (fresh : h.objects err = none) :
    Runs dispatch h (publicCall r (Operation.reduce d).label (.object o) [.object cb,seed])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨fn,_,bridge⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins (.reduce d) (.object o) [.object cb,seed]
  let start := enter h r fn
  let final := start.set err (errorCell (r.errorProto (.native .typeError)))
  obtain ⟨receiver,has,get⟩ := one (initial := initial) (opts := opts) (host := host)
    (policy := policy) (r := r) (h := start) (o := o) (v := v) found
  obtain ⟨f,live,_,_,callable,_⟩ := pop.live
  refine (bridge _ _).mpr ⟨final,final,.thrown (.object err),abrupt_iff.mpr
    (.inr ⟨o,1,start,receiver,by decide,.inr ⟨cb,f,rfl,live,callable,?_⟩⟩),⟨rfl,rfl⟩,rfl⟩
  change reduce dispatch o (.object cb) (indices d 1) (some seed) start final _
  rw [show indices d 1 = [0] by cases d <;> rfl]
  exact reduce_error.mpr (.inr ⟨[],0,[],start,some seed,[],[],rfl,.nil,
    step_error.mpr ⟨_,Ecma262.Index.zero_spelling,.inr ⟨_,has,.inr ⟨_,_,_,get,rfl,
      unbound_pop (h := start) (pop.after rfl) fresh _⟩⟩⟩⟩)

end Ecma262.Runtime.ArrayFolds.Sparse
