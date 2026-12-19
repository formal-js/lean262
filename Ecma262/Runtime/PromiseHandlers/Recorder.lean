module

public import Ecma262.Runtime.PromiseHandlers.Reentry

@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States ReferenceRecords
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {h f : Heap} {r caller : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {o a b fn : ObjectId} {c : Cell}
    {id : RecordId} {ctor x y : Value}
local notation "dispatch" => ecmaDispatch caller opts host policy

/-- A custom then which captures its inputs in a capability executor's
real shared record. No instance of the promise brand is required. -/
structure Recorder (r : Realm) (h : Heap) (o : ObjectId) (id : RecordId) (ctor : Value) : Prop where
  ready : ∃ c g, h.objects o = some c ∧ c.flavor = .ordinary ∧ c.typedArray = none ∧
    c.base.own (key "constructor") = some ⟨.data ctor true,true,true⟩ ∧
    c.base.own (key "then") = some ⟨.data (.object g) true,true,true⟩ ∧
    Code r h g (.promiseClosure (.executor id))
  empty : h.promiseRecords id = some (.executor .undefined .undefined)

theorem Recorder.extend (recorder : Recorder r h o id ctor) (keep : Extends h f) :
    Recorder r f o id ctor := by
  obtain ⟨c,g,found,shape,ordinary,first,second,code⟩ := recorder.ready
  exact ⟨⟨_,_,keep.1 _ _ found,shape,ordinary,first,second,keep.thenCode code⟩,
    keep.2 _ _ recorder.empty⟩

theorem Recorder.called (recorder : Recorder r h o id ctor) (x y : Value) :
    Runs dispatch h (invokeValue r (.object o) (key "then") [x,y])
      (store h id (.executor x y)) (.ok .undefined) := by
  obtain ⟨c,g,found,shape,plain,_,second,code⟩ := recorder.ready
  have getThen : Exact dispatch h (get o (key "then")) h (.object g) :=
    ProxyAudit.exact_data found (by
      simp [ecmaDispatch,runtimeDispatch,shape,plain,objectDispatch,ordinaryBody]) second _
  have callThen : Runs dispatch h (call (.object g) (.object o) [x,y])
      (store h id (.executor x y)) (.ok .undefined) := by
    rw [code.call_iff,(closures _ _ _ false _ _ _).2,active_normal]
    exact ⟨store (entered r g h) id (.executor x y),
      (executor (h := entered r g h) recorder.empty x y).mpr (by simp),rfl⟩
  change run _ _ _ _ _
  rw [ArrayJoin.run_invoked,ArrayJoin.invoked,objectFor,followed_success]
  refine .inl ⟨h,.object g,Conventions.method_iff.mp getThen.run,?_⟩
  simp only [←run_call]
  exact callThen

theorem Recorder.public_catch_call (recorder : Recorder r h o id ctor)
    (live : Record r h) (arg : Value) (tail : List Value) :
    Runs dispatch h (publicCall r (lit "catch") (.object o) (arg :: tail))
      (store h id (.executor .undefined arg)) (.ok .undefined) := by
  obtain ⟨g,_,bridge⟩ := public_catch (caller := caller) (opts := opts)
    (host := host) (policy := policy) live (.object o) (arg :: tail)
  let start := entered r g h
  have keep : Extends h start := ⟨fun _ _ eq => eq,fun _ _ eq => eq⟩
  refine (bridge _ _).mpr ⟨store start id (.executor .undefined arg),?_,rfl⟩
  rw [←catch_body]
  exact (recorder.extend keep).called _ _

theorem Recorder.constructor_value (recorder : Recorder r h o id ctor) :
    Exact dispatch h (get o (key "constructor")) h ctor := by
  obtain ⟨c,g,found,shape,plain,first,_⟩ := recorder.ready
  exact ProxyAudit.exact_data found (by
    simp [ecmaDispatch,runtimeDispatch,shape,plain,objectDispatch,ordinaryBody]) first _

/-- A null constructor is already invalid. Catch is generic enough to
call the receiver's then even in this case. -/
theorem Recorder.invalid (recorder : Recorder r h o id .null) (v : Value) :
    Runs dispatch h (PromiseFn.catchError r (.object o) v)
      (store h id (.executor .undefined v)) (.ok .undefined) ∧
    Runs dispatch h (PromiseFn.finallyDo r (.object o) v) h (.error (.fault .typeError)) := by
  refine ⟨recorder.called _ _,order.mpr (.inr ⟨_,?_,rfl⟩)⟩
  change run _ _ _ _ _
  rw [run_species,species]
  refine .inl ⟨h,.null,Conventions.method_iff.mp recorder.constructor_value.run,?_⟩
  exact .inr ⟨_,⟨rfl,rfl⟩,rfl⟩

theorem Recorder.defaults (recorder : Recorder r h o id .undefined) :
    Runs dispatch h (speciesConstructor r o r.promiseConstructor) h (.ok r.promiseConstructor) := by
  change run _ _ _ _ _
  rw [run_species,species]
  exact .inl ⟨h,.undefined,Conventions.method_iff.mp recorder.constructor_value.run,⟨rfl,rfl⟩⟩

theorem Recorder.identical (recorder : Recorder r h o id .undefined)
    (noncallable : slot Cell.callable x h h (.ok false)) :
    Runs dispatch h (PromiseFn.finallyDo r (.object o) x)
      (store h id (.executor x x)) (.ok .undefined) :=
  order.mpr (.inl ⟨h,_,recorder.defaults,(skipped noncallable).mpr (recorder.called x x)⟩)

theorem Recorder.distinct (recorder : Recorder r h o id .undefined)
    (yes : Has h Cell.callable fn) (free : h.objects a = none)
    (fresh : h.objects b = none) (ne : a ≠ b) :
    let mid := both h r r.promiseConstructor fn a b
    let final := store mid id (.executor (.object a) (.object b))
    Runs dispatch h (PromiseFn.finallyDo r (.object o) (.object fn)) final (.ok .undefined) ∧
      Handlers r final r.promiseConstructor fn a b ∧
      final.promiseRecords id = some (.executor (.object a) (.object b)) := by
  intro mid final
  obtain ⟨pair,keep⟩ := handlers (r := r) (ctor := r.promiseConstructor) (fn := fn) free fresh ne
  obtain ⟨_,foundA,otherA⟩ := pair.yes.live
  obtain ⟨_,foundB,otherB⟩ := pair.no.live
  refine ⟨order.mpr (.inl ⟨h,_,recorder.defaults,(paired yes).mpr ⟨a,b,free,fresh,ne,?_⟩⟩),
    ⟨ne,⟨_,foundA,otherA⟩,⟨_,foundB,otherB⟩⟩,stored _ _ _⟩
  exact (recorder.extend keep).called _ _

end Ecma262.Runtime.PromiseHandlers
