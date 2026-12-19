module

public import Ecma262.Runtime.TypedSorting.Execution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedSorting
open ReferenceRecords TypedConstructors Buffer
open Ecma262.Runtime.Sort (Stable permute)
open WeakConstructors (enter)
open Memory (Bytes)
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

variable {r src initial : Realm} {h : Heap} {e : Element} {n : Nat} {xs : Bytes}
    {o b a c : ObjectId} {host : Host} {opts : ScriptSyntax.Options} {access : SharedAccess}
local notation "dispatch" => ecmaDispatch initial opts host (some StableSort.policy)

private theorem retained {z : Heap} (data : Local h src e o b n xs)
    (frame : ∀ j, (h.objects j).isSome → z.objects j = h.objects j) :
    Local z src e o b n xs :=
  ⟨data.distinct,(frame o (by rw [data.view]; rfl)).trans data.view,
    (frame b (by rw [data.backing]; rfl)).trans data.backing,data.count⟩

private theorem other (fresh : h.objects a = none) (free : h.objects c = none)
    (j : ObjectId) (live : (h.objects j).isSome) :
    (finished h r e a c n).objects j = h.objects j := by
  have ja : j ≠ a := by rintro rfl; rw [fresh] at live; contradiction
  have jc : j ≠ c := by rintro rfl; rw [free] at live; contradiction
  simp only [finished,BufferConstructors.ready,Option.isSome_none,Bool.false_eq_true,ite_false,
    BufferConstructors.staged,staged,Heap.get_other _ _ _ _ ja,Heap.get_other _ _ _ _ jc]

/-- Build a fresh same-type destination using the actual intrinsic
constructor. The source and result may have different realms. -/
theorem local_copy (data : Local h src e o b n xs) (small : n < 2^53)
    (typed : Record r h e) (buffer : BufferConstructors.Record r h false access)
    (fresh : h.objects a = none) (free : h.objects c = none) (ne : a ≠ c)
    (room : BufferConstructors.Limits dispatch
      (staged (enter h r (r.typedConstructor e)) r e a) c r.arrayBufferProto (e.size*n) none) :
    ∃ z ys items π,
      Runs dispatch h (sortBuiltin r true true (.object o) .undefined) z (.ok (.object a)) ∧
      Local z r e a c n ys ∧ Local z src e o b n xs ∧ items.length = n ∧
      (∀ j v, items[j]? = some v → Decoded host.agent e xs j v) ∧
      Stable items table π ∧ Encoded host.agent e (permute items π) ys ∧
      (∀ j, (h.objects j).isSome → z.objects j = h.objects j) := by
  let m := finished h r e a c n
  have constructed : Runs dispatch h (construct (r.typedConstructor e) [.number (.ofInt n)])
      m (.ok a) := by
    apply (typed.sized_iff buffer (Sized.number _ small [])).mpr
    refine ⟨fresh,c,?_,room,rfl⟩
    rw [staged,Heap.get_other _ _ _ _ ne.symm]
    exact free
  have target : Local m r e a c n (DataBlocks.zeros (e.size*n)) :=
    Zeroed.localBuffer ⟨ne,finished_view ..,finished_buffer _ _ _ _ c n ne,room.1⟩
  have source : Local m src e o b n xs := retained data (other fresh free)
  have valid : setup dispatch r .copy (.object o) .undefined h m (.ok ⟨o,n,a⟩) := by
    have no : TypedCopy.tooShort n [.number (.ofInt n)] ≠ true :=
      fun bad => Nat.lt_irrefl n ((TypedCopy.exact_test (Nat.le_of_lt small)).mp bad)
    simp only [setup,ne_eq,not_true_eq_false,ite_false,TypedSorting.ready,ite_true,
      ← TypedIndex.run_validate]
    refine .inl ⟨_,_,validate_local data,.inl ⟨_,a,?_,rfl,rfl⟩⟩
    change TypedCopy.sameType dispatch r o n h m (.ok a)
    have view : TypedIndex.slots o h h (.ok (fixedTypedArray b e 0 n)) :=
      .inl ⟨_,_,⟨_,data.view,rfl,rfl⟩,rfl,rfl⟩
    refine .inl ⟨_,_,view,.inl ⟨m,a,?_,?_⟩⟩
    · rw [← run_invoke]
      exact constructed
    · refine .inl ⟨_,_,validate_local target,?_⟩
      change (if TypedCopy.tooShort n [.number (.ofInt n)] then failure .typeError
        else success a) m m (.ok a)
      rw [ite_eq_right no]
      exact ⟨rfl,rfl⟩
  obtain ⟨items,reads,decoded⟩ := read_all (host := host) (initial := initial) (opts := opts)
    (policy := some StableSort.policy) source small (i := 0) (k := n) (by simp)
  simp only [Nat.zero_add] at decoded
  have count := reads.length.2 rfl
  have fit : ∀ v ∈ items, Fits e v := by
    intro v mem
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
    exact (decoded i v here).fits
  obtain ⟨π,comparisons,ordered⟩ := concrete_complete (δ := dispatch) (o := o)
    (start := m) (r := r) (uniform fit)
  obtain ⟨z,ys,finish,last,encoded,frame⟩ := write_all (δ := dispatch) (realm := r) target small
    ((Sort.permute_length items π).trans count) (permute_fits fit π)
  have unchanged : ∀ j, (h.objects j).isSome → z.objects j = h.objects j := by
    intro j live
    have jc : j ≠ c := by rintro rfl; rw [free] at live; contradiction
    exact (frame j jc).trans (other fresh free j live)
  refine ⟨z,ys,items,π,?_,last,retained data unchanged,count,decoded,ordered,encoded,unchanged⟩
  apply (SortDispatch.Admissible.sortBuiltin_iff (δ := dispatch)
    (StableSort.admissible rfl) r true true (.object o) .undefined).mpr
  rw [← prepare_eq] at valid
  exact TypedFn.SortEvaluation.write valid
    (.sorted (ArraySorting.collect_ok.mpr reads) (compared_iff.mpr comparisons)) finish

end Ecma262.Runtime.TypedSorting
