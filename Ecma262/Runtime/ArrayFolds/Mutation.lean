module

public import Ecma262.Runtime.ArrayFolds.Sparse

@[expose] public section

namespace Ecma262.Runtime.ArrayFolds.Sparse
open StandardConstructors.Generic ReferenceRecords WeakConstructors Flatten
open ArrayFn (number)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {h : Heap} {n i : Nat} {c : Cell} {o cb : ObjectId} {initial r : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

abbrev Pop (r : Realm) (h : Heap) (cb : ObjectId) :=
  Entry r h cb (.array .pop) (lit "pop") 0 false

theorem pop_entry (ins : Flatten.Installed r h) : ∃ cb, Pop r h cb := by
  obtain ⟨cb,_,entry⟩ := ArrayPublic.entry (name := lit "pop") (arity := 0) (op := .pop)
    ins (by decide +kernel)
  exact ⟨cb,entry⟩

/-- Pop is dispatched by Call, including a second context entry and exit.
The order of writes is the successful delete followed by the length write. -/
theorem pop_call (pop : Pop r h cb) (shape : Shape c (n+1))
    (found : h.objects o = some c) (small : n+1 < 2^32) (args : List Value) :
    ∃ mid, dispatchCall dispatch (.object cb) (.object o) args h mid (.ok .undefined) ∧
      mid.objects o = some (lengthCell c n) ∧ Pop r mid cb := by
  have ne : cb ≠ o := by
    obtain ⟨f,live,_,_,callable,_⟩ := pop.live
    rintro rfl
    rw [found] at live
    cases live
    rw [shape.inactive] at callable
    contradiction
  let m := ((enter h r cb).set o c).set o (lengthCell c n)
  refine ⟨{m with contexts := h.contexts},?_,Heap.get_set _ _ _,pop.after ?_⟩
  · rw [←run_call,run,pop.call_iff,wrap,GlobalAudit.restored]
    refine ⟨m,BufferConstructors.exposed_ok.mpr ?_,rfl⟩
    exact shape.pop (h := enter h r cb) found small
  · change m.objects cb = _
    unfold m
    rw [Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ ne]
    rfl

/-- Even though Pop changes the length at *every single step*, there is
one call per original index (all holes). In ascending order this includes
indices beyond the shrunken length. This holds for every starting size
that fits the sparse receiver's bound. -/
theorem exhaust (pop : Pop r h cb) (xs : List Nat) (shape : Shape c xs.length)
    (found : h.objects o = some c) (small : xs.length < 2^32)
    (bound : ∀ i ∈ xs, i < 2^32 - 1) :
    ∃ last final, Rejected dispatch r o (.object cb) (.object o) xs h last ∧
      last.objects o = some final ∧ Shape final 0 := by
  induction xs generalizing h c with
  | nil => exact ⟨_,_,.nil,found,shape⟩
  | cons i xs ih =>
    obtain ⟨k,spell,ne⟩ := key (bound i (.head _))
    have get := (shape.absent (initial := initial) (opts := opts) (host := host)
      (policy := policy) found ne).2
    obtain ⟨mid,call,mutated,still⟩ := pop_call (initial := initial) (opts := opts)
      (host := host) (policy := policy) pop shape found small [.undefined,number i,.object o]
    have test : trial dispatch r o (.object cb) (.object o) i h mid (.ok none) :=
      trial_ok.mpr ⟨k,h,.undefined,.undefined,spell,get,call,rfl⟩
    obtain ⟨_,_,later,final,empty⟩ := ih still (shape.shrink _) mutated
      (Nat.lt_of_succ_lt small) (fun j mem => bound _ (.tail i mem))
    exact ⟨_,_,.cons test later,final,empty⟩

theorem find_pop (ins : Flatten.Installed r h) (pop : Pop r h cb) (shape : Shape c n)
    (found : h.objects o = some c) (small : n < 2^32) (d index : Bool) :
    ∃ last final,
      Runs dispatch h (publicCall r (Operation.find d index).label (.object o)
        [.object cb,.object o]) last (.ok (select index miss)) ∧
      last.objects o = some final ∧ Shape final 0 ∧ last.contexts = h.contexts := by
  obtain ⟨fn,_,bridge⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins (.find d index) (.object o) [.object cb,.object o]
  let start := enter h r fn
  obtain ⟨z,final,trace,last,empty⟩ := exhaust (initial := initial) (opts := opts)
    (host := host) (policy := policy) (h := start) (pop.after rfl) (indices d n)
    (by rw [count]; exact shape) (o := o) (c := c) found (by rwa [count]) (by
      intro i mem
      have := (visited d n i).mp mem
      omega)
  refine ⟨{z with contexts := h.contexts},final,(bridge _ _).mpr ⟨z,?_,rfl⟩,last,empty,rfl⟩
  obtain ⟨f,live,_,_,callable,_⟩ := pop.live
  refine success_iff.mpr ⟨o,n,start,cb,f,shape.snapshot found small,by omega,rfl,live,callable,?_⟩
  exact followed_ok.mpr ⟨z,miss,search_ok.mpr (.inl ⟨trace,rfl⟩),rfl,rfl⟩

/-- Unlike the searches, a reduction starting with an explicit value
never calls Pop on this receiver. Even an explicit undefined is returned. -/
theorem reduce_seed (ins : Flatten.Installed r h) (pop : Pop r h cb) (shape : Shape c n)
    (found : h.objects o = some c) (small : n < 2^32) (d : Bool) (seed : Value) :
    Runs dispatch h (publicCall r (Operation.reduce d).label (.object o)
        [.object cb,seed]) h (.ok seed) := by
  obtain ⟨fn,_,bridge⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins (.reduce d) (.object o) [.object cb,seed]
  let start := enter h r fn
  obtain ⟨f,live,_,_,callable,_⟩ := pop.live
  refine (bridge _ _).mpr ⟨start,success_iff.mpr
    ⟨o,n,start,cb,f,shape.snapshot found small,by omega,rfl,live,callable,?_⟩,rfl⟩
  refine reduce_ok.mpr ⟨[],[],shape.all_missing (h := start) found (indices d n) ?_ _ _⟩
  intro i mem
  have := (visited d n i).mp mem
  omega

theorem reduce_no_seed (ins : Flatten.Installed r h) (pop : Pop r h cb) (shape : Shape c n)
    (found : h.objects o = some c) (small : n < 2^32) (d : Bool)
    (fresh : h.objects err = none) :
    Runs dispatch h (publicCall r (Operation.reduce d).label (.object o) [.object cb])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨fn,_,bridge⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins (.reduce d) (.object o) [.object cb]
  let start := enter h r fn
  obtain ⟨f,live,_,_,callable,_⟩ := pop.live
  refine (bridge _ _).mpr ⟨start,start.set err (errorCell (r.errorProto (.native .typeError))),
    .fault .typeError,abrupt_iff.mpr (.inr ⟨o,n,start,shape.snapshot found small,by omega,
    .inr ⟨cb,f,rfl,live,callable,?_⟩⟩),⟨err,fresh,rfl,rfl⟩,rfl⟩
  refine reduce_error.mpr (.inl ⟨rfl,rfl,shape.all_missing (h := start) found (indices d n) ?_ _ _⟩)
  intro i mem
  have := (visited d n i).mp mem
  omega

end Ecma262.Runtime.ArrayFolds.Sparse
