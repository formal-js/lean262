module

public import Ecma262.Runtime.DataBlocks.Local

@[expose] public section

namespace Ecma262.Runtime.DataBlocks
open Memory (Bytes)

variable {δ : Dispatch} {h h' : Heap} {out : Outcome α}

def initEvent (id k : Nat) : MemoryEntry :=
  ⟨.write ⟨id,k,1⟩ .init true [0],[]⟩

def initialized (h : Heap) (id n : Nat) : Heap :=
  emit (install h id n) ((List.range n).map (initEvent id))

theorem init_entry (id n : Nat) (k : Nat) (valid : k < n) :
    (initialized h id n).memoryEvents[h.memoryEvents.length+k]? = some (initEvent id k) := by
  change (h.memoryEvents ++ (List.range n).map _)[h.memoryEvents.length+k]? = _
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp [valid]

theorem fresh_id (h : Heap) (id n : Nat) :
    (initialized h id n).sharedBlocks id = some n := by simp [initialized,emit,install]

theorem old_id (h : Heap) (id n k : Nat) (different : k ≠ id) :
    (initialized h id n).sharedBlocks k = h.sharedBlocks k := by
  simp [initialized,emit,install,different]

/-- The writes are distinct occurrences, also for an allocation of
length one. Each appends at the end of the agent's existing history. -/
theorem initializeEvents (id : Nat) (indices : List Nat) (tail : Program α) :
    Runs δ h (do
      for i in indices do
        Program.issue (.recordWrite ⟨id,i,1⟩ .init true [0])
      tail) h' out ↔ Runs δ (emit h (indices.map (initEvent id))) tail h' out := by
  induction indices generalizing h with
  | nil => rw [List.map_nil,emit_nil]; rfl
  | cons x xs ih =>
    rw [List.map_cons,show initEvent id x :: xs.map (initEvent id) =
      [initEvent id x] ++ xs.map (initEvent id) from rfl,←emit_add,←ih]
    simp only [List.forIn_cons]
    constructor
    · intro r
      cases r with
      | step cmd rest =>
        obtain ⟨_,rfl,rfl⟩ := evidence cmd
        exact rest
    · exact fun rest => .step (.recordWrite rfl) rest

theorem create_shared (n : Nat) :
    Runs δ h (createSharedByteDataBlock n) h' result ↔
      if δ.host.canAllocate h n true then
        ∃ id, h.sharedBlocks id = none ∧ h' = initialized h id n ∧ result = .ok (.shared id n)
      else h' = h ∧ result = .error (.fault .rangeError) := by
  constructor
  · intro r
    cases r with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := evidence cmd
      split
      · rename_i ok
        rw [ok] at tail
        cases tail with
        | step alloc rest =>
          obtain ⟨id,fresh,rfl,rfl⟩ := evidence alloc
          have last := (initializeEvents (δ := δ) (h := install _ id n) id (List.range n)
            (.done (DataBlock.shared id n))).mp rest
          cases last
          exact ⟨id,fresh,rfl,rfl⟩
      · rename_i no
        rw [Bool.eq_false_iff.mpr no] at tail
        cases tail
        exact ⟨rfl,rfl⟩
  · split
    · rename_i ok
      rintro ⟨id,fresh,rfl,rfl⟩
      refine .step .canAllocate ?_
      rw [ok]
      refine .step (.newSharedBlock fresh) ?_
      exact (initializeEvents id (List.range n) (.done (DataBlock.shared id n))).mpr .done
    · rename_i no
      rintro ⟨rfl,rfl⟩
      refine .step .canAllocate ?_
      rw [Bool.eq_false_iff.mpr no]
      exact .done

def readEntry (src offset : Nat) (x : Fin 256) : MemoryEntry :=
  ⟨.read ⟨src,offset,1⟩ false true,[x]⟩

def writeEntry (dst offset : Nat) (x : Fin 256) : MemoryEntry :=
  ⟨.write ⟨dst,offset,1⟩ .unordered true [x],[]⟩

theorem read_byte (src i : Nat) (k : Outcome Bytes → Program α) :
    Runs δ h (.step (.recordRead ⟨src,i,1⟩ false true) k) h' out ↔
      ∃ x, Runs δ (emit h [readEntry src i x]) (k (.ok [x])) h' out := by
  constructor
  · intro r
    cases r with
    | step cmd tail =>
      obtain ⟨bs,size,rfl,rfl⟩ := evidence cmd
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp size
      exact ⟨x,tail⟩
  · rintro ⟨x,r⟩
    exact .step (.recordRead (chosen := [x]) rfl) r

theorem write_byte (dst i : Nat) (x : Fin 256) (k : Outcome Unit → Program α) :
    Runs δ h (.step (.recordWrite ⟨dst,i,1⟩ .unordered true [x]) k) h' out ↔
      Runs δ (emit h [writeEntry dst i x]) (k (.ok ())) h' out := by
  constructor
  · intro r
    cases r with
    | step cmd tail =>
      obtain ⟨_,rfl,rfl⟩ := evidence cmd
      exact tail
  · exact fun r => .step (.recordWrite rfl) r

end Ecma262.Runtime.DataBlocks
