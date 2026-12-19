module

public import Ecma262.Runtime.TypedMoves.Fixed

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ReferenceRecords TypedIndex TypedConstructors Memory Buffer
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

/-- A local model indexed by the actual element kind and length. -/
structure Block (e : Element) (n : Nat) where
  data : Bytes
  size : data.length = e.size * n

abbrev Sample (e : Element) := {v : Numeric // e.compatible v}

variable {h : Heap} {r : Realm} {δ : Dispatch} {e : Element} {o b : ObjectId}
  {n m start : Nat}

/-- Decode using the agent's specified byte order. -/
def Block.load (a : AgentSettings) (xs : Block e n) (i : Fin n) : Sample e :=
  let raw := (xs.data.drop (i.val * e.size)).take e.size
  have size : raw.length = e.size := by
    have le := Nat.mul_le_mul_right e.size i.isLt
    rw [Nat.succ_mul] at le
    rw [List.length_take,List.length_drop,xs.size,Nat.mul_comm e.size,Nat.min_eq_left (by omega)]
  ⟨rawBytesToNumeric e raw a.littleEndian size,by cases e <;> rfl⟩

def Block.store (a : AgentSettings) (xs : Block e n) (i : Fin n) (v : Sample e) : Block e n :=
  let raw := numericToRawBytes a.nan 0 e v.val a.littleEndian v.property
  have fit : i.val * e.size + raw.length ≤ xs.data.length := by
    rw [show raw.length = e.size from raw_size ..,xs.size,← Nat.succ_mul,Nat.mul_comm e.size]
    exact Nat.mul_le_mul_right _ i.isLt
  ⟨replaceBytes xs.data (i.val * e.size) raw,(DataBlocks.replace_length fit).trans xs.size⟩

/-- Both values are taken from the same pre-write block. Reversal
decodes then encodes them, unlike the raw copyWithin byte walk. -/
def Block.swap (a : AgentSettings) (xs : Block e n) (i j : Fin n) :=
  let x := Block.load a xs i
  let y := Block.load a xs j
  let first := xs.store a i y
  first.store a j x

variable {xs : Block e n}
theorem load_ok (data : Local h r e o b n xs.data) (small : n < 2^53) (i : Fin n) :
    getElement δ o (.ofInt i.val) h h (.ok (typedValue (Block.load δ.host.agent xs i).val)) := by
  rw [← TypedIndex.run_get]
  have idx := (Index.typed_index_iff _ _).mpr
    (Index.at_ofInt i.val (Nat.lt_trans i.isLt small))
  apply data.read idx i.isLt
  rfl

theorem store_ok (data : Local h r e o b n xs.data) (small : n < 2^53) (i : Fin n)
    (v : Sample e) :
    let ys := xs.store δ.host.agent i v
    let z := h.set b (localBuffer r e n ys.data)
    setElement δ r o (.ofInt i.val) (typedValue v.val) h z (.ok ()) ∧ Local z r e o b n ys.data := by
  intro ys z
  have idx := (Index.typed_index_iff _ _).mpr
    (Index.at_ofInt i.val (Nat.lt_trans i.isLt small))
  rw [← run_set]
  exact ⟨data.write idx i.isLt v.property r, data.distinct,
    (Heap.get_other _ _ _ _ data.distinct).trans data.view,Heap.get_set ..,ys.size⟩

def transform (step : Fin m → α → α) (init : α) :=
  (List.finRange m).foldl (fun x i => step i x) init

theorem maintain {step : Nat → Effect Unit} {P : Heap → α → Prop}
    (f : Fin m → α → α) {x : α} (initial : P h x)
    (one : ∀ (i : Fin m) (s : Heap) (y : α), P s y →
      ∃ t, step (start + i.val) s t (.ok ()) ∧ P t (f i y)) :
    ∃ z, walk step start m h z (.ok ()) ∧ P z (transform f x) := by
  induction m generalizing h x start with
  | zero => exact ⟨h,⟨rfl,rfl⟩,initial⟩
  | succ m ih =>
    obtain ⟨next,go,p⟩ := one 0 h x initial
    obtain ⟨z,later,last⟩ := ih (start := start+1) (fun i => f i.succ) p (by
      intro j s y ok
      simpa [Nat.add_assoc,Nat.add_comm 1] using one j.succ s y ok)
    refine ⟨z,.inl ⟨next,(),go,later⟩,?_⟩
    simpa only [transform,List.finRange_succ,List.foldl_cons,List.foldl_map] using last

def reversed (a : AgentSettings) (xs : Block e n) :=
  transform (m := n/2) (fun i ys =>
    Block.swap a ys ⟨i.val,by omega⟩ ⟨n-i.val-1,by omega⟩) xs

theorem reverse_fixed (data : Local h r e o b n xs.data) (small : n < 2^53) :
    ∃ z, Runs δ h (TypedFn.reverse r (.object o)) z (.ok (.object o)) ∧
      Local z r e o b n (reversed δ.host.agent xs).data := by
  let a := δ.host.agent
  let swap := fun (i : Fin (n/2)) (ys : Block e n) =>
    ys.swap a ⟨i.val,by omega⟩ ⟨n-i.val-1,by omega⟩
  have all := maintain (h := h) (x := xs) (start := 0)
    (P := fun s (ys : Block e n) => Local s r e o b n ys.data)
    (step := exchange δ r (fixed o b e n)) swap data (by
      intro i s ys prior
      let lo : Fin n := ⟨i.val,by omega⟩
      let hi : Fin n := ⟨n-i.val-1,by omega⟩
      obtain ⟨putLo,middle⟩ := store_ok (δ := δ) prior small lo (ys.load a hi)
      obtain ⟨putHi,final⟩ := store_ok (δ := δ) middle small hi (ys.load a lo)
      rw [Nat.zero_add]
      exact ⟨_,.inl ⟨_,_,load_ok (δ := δ) prior small lo,
        .inl ⟨_,_,load_ok (δ := δ) prior small hi,.inl ⟨_,_,putLo,putHi⟩⟩⟩,final⟩)
  obtain ⟨z,go,done⟩ := all
  refine ⟨z,?_,done⟩
  change run δ _ _ _ _
  rw [reverse_eq]
  exact .inl ⟨_,_,fixed_bounds (δ := δ) data,.inl ⟨_,_,go,rfl,rfl⟩⟩

def filled (a : AgentSettings) (xs : Block e n) (v : Sample e) (first last : Nat)
    (endAt : last ≤ n) : Block e n :=
  transform (m := last-first) (fun i ys =>
    Block.store a ys ⟨first+i.val,by omega⟩ v) xs

theorem fill_fixed (data : Local h r e o b n xs.data) (small : n < 2^53)
    (v : Sample e) (first last : Nat) (beginAt : first ≤ n) (stop : last ≤ n) :
    ∃ z, Runs δ h (TypedFn.fill r (.object o) (typedValue v.val) (ArrayFn.number first)
      (ArrayFn.number last)) z (.ok (.object o)) ∧
      Local z r e o b n (filled δ.host.agent xs v first last stop).data := by
  let step := fun (i : Fin (last-first)) (ys : Block e n) =>
    ys.store δ.host.agent ⟨first+i.val,by omega⟩ v
  have all := maintain (h := h) (x := xs) (start := first)
    (P := fun s (ys : Block e n) => Local s r e o b n ys.data)
    (step := place δ r o v.val) step data (by
      intro i s ys prior
      obtain ⟨put,next⟩ := store_ok (δ := δ) prior small ⟨first+i.val,by omega⟩ v
      exact ⟨_,put,next⟩)
  have conv : convert δ r e (typedValue v.val) h h (.ok v.val) := by
    rw [← run_convert]
    obtain ⟨num,ok⟩ := v
    cases num <;> simp only [Element.compatible] at ok <;>
      simp only [typedArrayConvert,ok] <;> exact Runs.done
  obtain ⟨z,go,done⟩ := all
  refine ⟨z,?_,done⟩
  change run δ _ _ _ _
  rw [fill_eq]
  refine .inl ⟨_,_,fixed_bounds (δ := δ) data,.inl ⟨_,_,conv,.inl ⟨_,_,
    absolute (δ := δ) r h small beginAt,.inl ⟨_,_,endAt (δ := δ) r h small stop,
    .inl ⟨_,_,fixed_bounds (δ := δ) data,?_⟩⟩⟩⟩⟩
  rw [← Nat.min_eq_left stop] at go
  exact .inl ⟨_,_,go,rfl,rfl⟩

def cloned (a : AgentSettings) (source blank : Block e n) :=
  transform (m := n) (fun i ys =>
    Block.store a ys i (source.load a ⟨n-i.val-1,by omega⟩)) blank

theorem toReversed_fixed {target buf : ObjectId} {created : Heap} {blank : Block e n}
    (data : Local h r e o b n xs.data) (small : n < 2^53)
    (ctor : sameType δ r o n h created (.ok target))
    (prev : Local created r e o b n xs.data)
    (newArray : Local created r e target buf n blank.data) (diff : o ≠ buf) (different : b ≠ buf) :
    ∃ z, Runs δ h (TypedFn.toReversed r (.object o)) z (.ok (.object target)) ∧
      Local z r e o b n xs.data ∧
      Local z r e target buf n (cloned δ.host.agent xs blank).data := by
  let step := fun (i : Fin n) (ys : Block e n) =>
    ys.store δ.host.agent i (xs.load δ.host.agent ⟨n-i.val-1,by omega⟩)
  have all := maintain (h := created) (x := blank) (start := 0)
    (P := fun s (ys : Block e n) => Local s r e o b n xs.data ∧ Local s r e target buf n ys.data)
    (step := duplicate δ r (fixed o b e n) target) step ⟨prev,newArray⟩ (by
      rintro i s ys ⟨old,new⟩
      let j : Fin n := ⟨n-i.val-1,by omega⟩
      obtain ⟨put,next⟩ := store_ok (δ := δ) new small i (xs.load δ.host.agent j)
      rw [Nat.zero_add]
      exact ⟨_,.inl ⟨_,_,load_ok (δ := δ) old small j,put⟩,⟨old.distinct,
        (Heap.get_other _ _ _ _ diff).trans old.view,
        (Heap.get_other _ _ _ _ different).trans old.backing,old.count⟩,next⟩)
  obtain ⟨z,go,preserved,done⟩ := all
  refine ⟨z,?_,preserved,done⟩
  change run δ _ _ _ _
  rw [toReversed_eq]
  exact .inl ⟨_,_,fixed_bounds (δ := δ) data,.inl ⟨_,_,ctor,.inl ⟨_,_,go,rfl,rfl⟩⟩⟩

end Ecma262.Runtime.TypedMoves
