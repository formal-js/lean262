module

public import Ecma262.Runtime.TypedMoves.Bounds

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open Memory ReferenceRecords ArrayMoves
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Invariant after the first i successful byte writes. A destination
position not yet visited still has its original byte, as does every
position outside the destination. -/
structure Patch (old current : Bytes) (src dst count i : Nat) : Prop where
  length : current.length = old.length
  wrote : ∀ j < i, current[dst + offset src dst count j]? = old[src + offset src dst count j]?
  unchanged : ∀ k, (∀ j < i, k ≠ dst + offset src dst count j) → current[k]? = old[k]?

variable {old xs : Bytes} {src dst count i j : Nat}

theorem Patch.start (xs : Bytes) (src dst count : Nat) : Patch xs xs src dst count 0 :=
  ⟨rfl,by simp,fun _ _ => rfl⟩

theorem Patch.unread (p : Patch old xs src dst count i) (more : i < count) :
    xs[src + offset src dst count i]? = old[src + offset src dst count i]? :=
  p.unchanged _ fun _ before => Ne.symm (no_overwrite before more)

theorem replace_one (k : Nat) (x : Fin 256) (ok : k < xs.length) :
    replaceBytes xs k [x] = xs.set k x := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a ys ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have tail := ih k (by simpa using ok)
      exact congrArg (List.cons a) tail

theorem Patch.step (p : Patch old xs src dst count i) (more : i < count)
    (room : dst + count ≤ old.length)
    (read : xs[src + offset src dst count i]? = some value) :
    Patch old (replaceBytes xs (dst + offset src dst count i) [value]) src dst count (i+1) := by
  have bound := (offset_range (src := src) (dst := dst) more).1
  have inside : dst + offset src dst count i < xs.length := by rw [p.length]; omega
  rw [replace_one _ _ inside]
  refine ⟨by rw [List.length_set,p.length],?_,?_⟩
  · intro j before
    rw [List.getElem?_set,ite_eq_left inside]
    by_cases eq : i = j
    · subst j
      rw [ite_eq_left rfl,← p.unread more,read]
    · rw [ite_eq_right (fun same => eq (offset_injective more (by omega)
        (Nat.add_left_cancel same)))]
      exact p.wrote j (by omega)
  · intro k outside
    rw [List.getElem?_set,ite_eq_right (Ne.symm (outside i (by omega)))]
    exact p.unchanged k fun j b => outside j (by omega)

theorem Patch.copied (p : Patch old xs src dst count count) (inside : i < count) :
    xs[dst + i]? = old[src + i]? := by
  obtain ⟨lt,inv⟩ := offset_range (src := src) (dst := dst) inside
  have copy := p.wrote _ lt
  rw [inv] at copy
  exact copy


/-- The complete mutation matches a slice taken before any writes. This
holds in both overlap directions, for equal ranges, and for disjoint ranges. -/
theorem Patch.result (p : Patch old xs src dst count count)
    (left : src + count ≤ old.length) (right : dst + count ≤ old.length) :
    xs = replaceBytes old dst ((old.drop src).take count) := by
  have size : ((old.drop src).take count).length = count := by
    simp only [List.length_take,List.length_drop,Nat.min_eq_left (by omega : count ≤ old.length - src)]
  have pre : (old.take dst).length = dst := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have total : (old.take dst ++ (old.drop src).take count).length = dst + count := by
    rw [List.length_append,pre,size]
  apply List.ext_getElem?
  intro k
  unfold replaceBytes
  by_cases beyond : dst + count ≤ k
  · rw [List.getElem?_append_right (by omega),total,size,List.getElem?_drop,
      Nat.add_sub_of_le beyond]
    exact p.unchanged k fun j lt => by
      have := (offset_range (src := src) (dst := dst) lt).1
      omega
  rw [List.getElem?_append_left (by omega)]
  by_cases low : k < dst
  · rw [List.getElem?_append_left (by omega),List.getElem?_take,ite_eq_left low]
    exact p.unchanged k (by intros; omega)
  rw [List.getElem?_append_right (by omega),pre,List.getElem?_take,
    ite_eq_left (by omega),List.getElem?_drop]
  have eq := p.copied (i := k-dst) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at eq

variable {δ : Dispatch} {h : Heap} {buf : ObjectId} {backing : Cell} {b : BufferSlots}

theorem update_same (slot : backing.buffer = some b) (data : b.data = some (.localBytes xs)) :
    Uint8Audit.update backing b xs = backing := by
  unfold Uint8Audit.update
  rw [← data]
  change {backing with buffer := some b} = backing
  rw [← slot]

theorem local_walk (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes xs)) (p : Patch old xs src dst count i)
    (left : src + count ≤ old.length) (right : dst + count ≤ old.length)
    (finish : i + j = count) :
    ∃ final, Prefix (byteAt δ buf buf src dst count (backward src dst count)) i j h final ∧
      final.objects buf = some (Uint8Audit.update backing b (replaceBytes old dst
        ((old.drop src).take count))) ∧
      ∀ other, other ≠ buf → final.objects other = h.objects other := by
  induction j generalizing i h backing b xs with
  | zero =>
    rw [Nat.add_zero] at finish
    subst i
    rw [← p.result left right,update_same slot data]
    exact ⟨_,.nil,found,fun _ _ => rfl⟩
  | succ j ih =>
    have more : i < count := by omega
    let off := offset src dst count i
    have bound : off < count := (offset_range more).1
    have len := p.length
    have rd : src + off < xs.length := by omega
    have wr : dst + off < xs.length := by omega
    let value := xs[src + off]
    let updated := replaceBytes xs (dst + off) [value]
    let next := Uint8Audit.update backing b updated
    let m := h.set buf next
    have pref : Patch old updated src dst count (i+1) :=
      p.step more right (List.getElem?_eq_getElem rd)
    have first : byteAt δ buf buf src dst count (backward src dst count) i h m (.ok ()) :=
      .inl ⟨_,_,Uint8Audit.readByte (δ := δ) found slot data (List.drop_eq_getElem_cons rd),
        Uint8Audit.writeByte (δ := δ) found slot data wr value⟩
    obtain ⟨z,tail,endAt,others⟩ := ih (Heap.get_set h buf next)
      (b := {b with data := some (.localBytes updated)}) rfl rfl pref (by omega)
    exact ⟨_,.cons first tail,endAt,fun o ne => (others o ne).trans (Heap.get_other _ _ _ _ ne)⟩

theorem local_copy (found : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes xs))
    (left : src + count ≤ xs.length) (right : dst + count ≤ xs.length) :
    ∃ final, Runs δ h (TypedFn.copyBytes buf buf src dst count (backward src dst count))
      final (.ok ()) ∧
      final.objects buf = some (Uint8Audit.update backing b (replaceBytes xs dst
        ((xs.drop src).take count))) ∧
      ∀ other, other ≠ buf → final.objects other = h.objects other := by
  obtain ⟨z,pref,endAt,others⟩ := local_walk (δ := δ) found slot data
    (Patch.start xs src dst count) left right (Nat.zero_add count)
  refine ⟨z,?_,endAt,others⟩
  change run δ _ _ _ _
  rw [copy_bytes,walk_ok]
  exact pref

end Ecma262.Runtime.TypedMoves
