module

public import Ecma262.Runtime.BufferSlice.Inputs
public import Ecma262.Runtime.BufferConstructors.Inheritance

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open Memory DataBlocks ReferenceRecords Sharing BufferConstructors StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h : Heap} {o target : ObjectId} {b : BufferSlots}
  {isShared : Bool} {access : SharedAccess} {n id : Nat}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem getter (ins : Record r h isShared access) :
    Runs dispatch h (get (ctor isShared r) (.sym r.speciesSymbol)) h
      (.ok (.object (ctor isShared r))) := by
  let owner := ctor isShared r
  obtain ⟨fn,entry,call⟩ := ins.species_call (initial := initial) (opts := opts)
    (host := host) (policy := policy) (.object owner)
  obtain ⟨c,found,_,tag,_⟩ := ins.constructor.live
  simp only [own,found,Option.bind_some] at entry
  refine .step (.invoke found (body := ordinaryGet owner (.sym r.speciesSymbol)
    (.object owner)) ?_ ?_) .done
  · simp [owner,ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  refine .step (.invoke found (body := .done (some ⟨.accessor (some fn) none,false,true⟩))
    ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,entry]
  exact call

theorem intrinsic (ins : Record r h isShared access)
    (source : h.objects o = some (filled (proto isShared r) b)) :
    PromiseAudit.species dispatch r o (ctor isShared r) h h (.ok (ctor isShared r)) := by
  obtain ⟨_,found,_,_,_,enabled,_⟩ := ins.constructor.live
  rw [← PromiseAudit.run_species]
  refine PromiseAudit.selected ?_ (getter ins) ⟨_,found,enabled⟩
  exact ins.inherited (arity := some 1) (fn := ctor isShared r) source rfl ins.backward .done

theorem create_fixed (ins : Record r h false access)
    (source : h.objects o = some (filled r.arrayBufferProto b))
    (fresh : h.objects target = none) (small : n < 2^53) :
    create (ecmaDispatch r) r false o n h (ready h target r.arrayBufferProto n none)
      (.ok target) :=
  .inl ⟨_,_,intrinsic (initial := r) (opts := {}) (host := {}) (policy := none) ins source,
    Conventions.method_iff.mp (ins.new_fixed fresh small)⟩

theorem create_shared (ins : Record r h true access)
    (source : h.objects o = some (filled r.sharedArrayBufferProto b))
    (fresh : h.objects target = none) (small : n < 2^53) (free : h.sharedBlocks id = none) :
    create (ecmaDispatch r) r true o n h (fixedReady h target r.sharedArrayBufferProto id n)
      (.ok target) :=
  .inl ⟨_,_,intrinsic (initial := r) (opts := {}) (host := {}) (policy := none) ins source,
    Conventions.method_iff.mp (ins.new_shared fresh small free)⟩

theorem absolute (δ : Dispatch) (r : Realm) (h : Heap) (small : n < 2^53) (le : i ≤ n) :
    ArrayMoves.clamped δ r (ArrayFn.number i) n h h (.ok i) := by
  obtain ⟨m,eq⟩ := Index.representable i (by omega)
  have cvt : toIntegerOrInfinity r.options (ArrayFn.number i) = .done (.finite i) := by
    rw [ArrayFn.number,Index.exact_integer eq]
    have bits : (Number.finite false m).intForBits = i := by
      rw [Number.intForBits,eq,Nat.mul_div_cancel i (by decide : 0 < Number.scale)]
      rfl
    exact congrArg (fun z => Eval.done (Extended.finite z)) bits
  simp only [ArrayMoves.clamped,cvt,OperatorsAudit.coercion,followed_success,ArrayMoves.clamp,
    ite_eq_right (by omega : ¬ (i : Int) < 0),Int.toNat_natCast,Nat.min_eq_left le]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.BufferSlice
