module

public import Ecma262.Runtime.ArrayCallbacks.Order

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

open WeakConstructors (Entry enter)
open Flatten (Installed Link publicCall)
variable {op : Method} {mode : Mode}

/-- Public constructive rule. The heap after the receiver and length
snapshot is also the heap in which callability must hold. -/
theorem start (take : Runs δ h (ArrayFn.receiver r recv) mid (.ok (o,len)))
    (callable : check (argument args 0) mid mid (.ok ()))
    (init : resultMode δ r o len op mid startHeap (.ok mode))
    (steps : scan δ ⟨r,o,argument args 0,argument args 1,mode⟩ 0 len 0 startHeap final out) :
    effect δ r op recv args h final out := by
  have box : ArrayPublic.receiver δ r recv h mid (.ok (o,len)) := by
    rw [← ArrayPublic.run_receiver]
    exact take
  exact .inl ⟨_,_,box,.inl ⟨_,_,callable,.inl ⟨_,_,init,steps⟩⟩⟩

theorem callback {label : JSString} {code : Builtin} {arity : Nat} {ctor : Bool}
    (entry : Entry r h fn code label arity ctor) :
    check (.object fn) h h (.ok ()) := by
  obtain ⟨c,live,_,_,yes,_⟩ := entry.live
  exact .inl ⟨_,true,.inl ⟨_,c,⟨_,live,rfl,rfl⟩,rfl,congrArg Except.ok yes.symm⟩,rfl,rfl⟩

theorem ok (ins : Installed r h)
    (action : ∀ fn, effect (ecmaDispatch r) r op recv args (enter h r fn) (enter final r fn) (.ok v))
    (same : final.contexts = h.contexts) :
    Runs (ecmaDispatch r) h (publicCall r op.label recv args) final (.ok v) := by
  obtain ⟨fn,link⟩ := ArrayPublic.entry ins (listed op)
  refine (observed_iff (op := op) ins link).mpr ⟨_,action fn,?_⟩
  rw [← same]; rfl

theorem fault (ins : Installed r h) (space : final.objects err = none)
    (action : ∀ fn, effect (ecmaDispatch r) r op recv args (enter h r fn) (enter final r fn)
      (.error (.fault reason))) (same : final.contexts = h.contexts) :
    Runs (ecmaDispatch r) h (publicCall r op.label recv args)
      (final.set err (errorCell (r.errorProto (.native reason)))) (.error (.thrown (.object err))) := by
  obtain ⟨fn,link⟩ := ArrayPublic.entry ins (listed op)
  refine (observed_iff (op := op) ins link).mpr ⟨_,_,_,action fn,⟨err,space,rfl,rfl⟩,?_⟩
  rw [← same]; rfl

theorem noncallable (ins : Installed r h) (op : Method)
    (take : ∀ fn, Runs (ecmaDispatch r) (enter h r fn) (ArrayFn.receiver r recv)
      (enter final r fn) (.ok (o,len))) (same : final.contexts = h.contexts)
    (reject : slot Cell.callable (argument args 0) final final (.ok false))
    (space : final.objects err = none) :
    Runs (ecmaDispatch r) h (publicCall r op.label recv args)
      (final.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  refine fault ins space (fun fn => ?_) same
  have checkAt : slot Cell.callable (argument args 0) (enter final r fn) (enter final r fn) (.ok false) := by
    cases eq : argument args 0 with
    | object obj =>
      rw [eq] at reject
      obtain ⟨_,c,⟨_,found,rfl,eq'⟩,_,result⟩ := followed_ok.mp reject
      cases eq'
      exact .inl ⟨_,c,⟨_,found,rfl,rfl⟩,rfl,result⟩
    | _ => exact ⟨rfl,rfl⟩
  have receive : ArrayPublic.receiver (ecmaDispatch r) r recv (enter h r fn)
      (enter final r fn) (.ok (o,len)) := by
    rw [← ArrayPublic.run_receiver]
    exact take fn
  exact .inl ⟨_,_,receive,.inr ⟨_,.inl ⟨_,false,checkAt,rfl,rfl⟩,rfl⟩⟩

end Ecma262.Runtime.ArrayCallbacks
