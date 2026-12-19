module

public import Ecma262.Runtime.Binary

@[expose] public section

namespace Ecma262.Runtime.DataBlocks
open Memory (Bytes)

variable {δ : Dispatch} {h h' : Heap} {n i j : Nat} {xs ys : Bytes}

def install (h : Heap) (id size : Nat) : Heap :=
  {h with sharedBlocks := fun i => if i = id then some size else h.sharedBlocks i}

def emit (h : Heap) (events : List MemoryEntry) : Heap :=
  {h with memoryEvents := h.memoryEvents ++ events}

theorem emit_nil (h : Heap) : emit h [] = h := by simp [emit]
theorem emit_add (h : Heap) (xs ys : List MemoryEntry) :
    emit (emit h xs) ys = emit h (xs ++ ys) := by simp [emit]

def Evidence (δ : Dispatch) (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .resolve (some x), out => h' = h ∧ out = .ok x
  | _, .canAllocate size shared, out =>
    h' = h ∧ out = .ok (δ.host.canAllocate h size shared)
  | _, .newSharedBlock size, out =>
    ∃ id, h.sharedBlocks id = none ∧ h' = install h id size ∧ out = .ok id
  | _, .recordWrite r order nt bs, out =>
    bs.length = r.size ∧ h' = emit h [⟨.write r order nt bs,[]⟩] ∧ out = .ok ()
  | _, .recordRead r sc nt, out =>
    ∃ bs, bs.length = r.size ∧ h' = emit h [⟨.read r sc nt,bs⟩] ∧ out = .ok bs
  | _, _, _ => True

theorem evidence {cmd : Command α} (step : Executes δ h cmd h' result) :
    Evidence δ h h' cmd result := by
  cases step <;> try exact True.intro
  case resolve => exact ⟨rfl,rfl⟩
  case canAllocate => exact ⟨rfl,rfl⟩
  case newSharedBlock fresh => exact ⟨_,fresh,rfl,rfl⟩
  case recordWrite size => exact ⟨size,rfl,rfl⟩
  case recordRead size => exact ⟨_,size,rfl,rfl⟩

def rangeTest (b : DataBlock) (i n : Nat) : Program Unit := do
  if i+n > b.size then return ← required none

theorem in_range {b : DataBlock} (fits : i+n ≤ b.size) :
    rangeTest b i n = .done () := by
  unfold rangeTest
  rw [ite_eq_right (Nat.not_lt.mpr fits)]
  rfl

/-- The contents of a local block can change, its identity and size
cannot. Two freshly allocated zero-filled blocks can have identical
contents. The store key, not equality of the byte sequences, determines
which aliases see a write. -/
abbrev Store := Nat → Option Bytes

def update (store : Store) (id : Nat) (bytes : Bytes) : Store :=
  fun k => if k = id then some bytes else store k

theorem get_update (store : Store) (id : Nat) (bytes : Bytes) :
    update store id bytes id = some bytes := ite_eq_left rfl

theorem other (store : Store) (bytes : Bytes) (ne : i ≠ j) :
    update store j bytes i = store i := ite_eq_right ne

def zeros (n : Nat) : Bytes := List.replicate n 0

theorem zero_iff {x : Fin 256} : (zeros n)[i]? = some x ↔ i < n ∧ x = 0 := by
  by_cases hi : i < n <;> simp [zeros,hi,eq_comm]

theorem create (n : Nat) :
    Runs δ h (createByteDataBlock n) h' result ↔
      h' = h ∧ result = if n < 2^53 ∧ δ.host.canAllocate h n false = true
        then .ok (.localBytes (zeros n)) else .error (.fault .rangeError) := by
  unfold createByteDataBlock
  split
  · rename_i tooLarge
    rw [ite_eq_right (fun yes => Nat.not_lt.mpr tooLarge yes.1)]
    constructor
    · intro r; cases r; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  · rename_i small
    cases ok : δ.host.canAllocate h n false <;> simp only [Nat.lt_of_not_ge small,
      true_and,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      constructor
      · intro r
        cases r with
        | step cmd tail =>
          obtain ⟨rfl,rfl⟩ := evidence cmd
          rw [ok] at tail
          cases tail
          exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        refine .step .canAllocate ?_
        rw [ok]
        exact .done

/-- A Fresh identity can be supplied independently of the byte contents.
On return, it names precisely the initialized mutable sequence. -/
def Allocated (before after : Store) (id count : Nat) :=
  before id = none ∧ after id = some (zeros count) ∧ ∀ k, k ≠ id → after k = before k

theorem allocated (old : Store) (id : Nat) (fresh : old id = none)
    (run : Runs δ h (createByteDataBlock n) h' (.ok b)) :
    h' = h ∧ n < 2^53 ∧ b = .localBytes (zeros n) ∧
    Allocated old (update old id (zeros n)) id n := by
  obtain ⟨eq,r⟩ := (create _).mp run
  split at r
  · rename_i ok
    cases r
    exact ⟨eq,ok.1,rfl,fresh,get_update ..,fun _ ne => other _ _ ne⟩
  · contradiction

theorem replace_length (bound : i + xs.length ≤ ys.length) :
    (replaceBytes ys i xs).length = ys.length := by
  simp [replaceBytes]
  omega

theorem at_byte (bound : i + xs.length ≤ ys.length) (k : Nat) :
    (replaceBytes ys i xs)[k]? =
      if i ≤ k ∧ k < i + xs.length then xs[k-i]? else ys[k]? := by
  have first : (ys.take i).length = i := by simp; omega
  have cut : (ys.take i ++ xs).length = i + xs.length := by rw [List.length_append,first]
  by_cases before : k < i
  · rw [ite_eq_right (by omega),replaceBytes,List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega),List.getElem?_take]
    simp [before]
  by_cases atEnd : k < i + xs.length
  · rw [ite_eq_left (by omega),replaceBytes,List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega),first]
  rw [ite_eq_right (by omega),replaceBytes,List.getElem?_append_right (by omega),
    cut,List.getElem?_drop]
  congr 1
  omega

def slice (xs : Bytes) (i n : Nat) := (xs.drop i).take n

theorem slice_length (src : i+n ≤ xs.length) : (slice xs i n).length = n := by
  simp [slice]
  omega

theorem local_copy (src : i+n ≤ xs.length) (dst : j+n ≤ ys.length) :
    Runs δ h (copyDataBlockBytes (.localBytes ys) j (.localBytes xs) i n) h' out ↔
      h' = h ∧ out = .ok (.localBytes (replaceBytes ys j (slice xs i n))) := by
  change Runs δ h (do
    rangeTest (.localBytes xs) i n
    rangeTest (.localBytes ys) j n
    return .localBytes (replaceBytes ys j (slice xs i n))) h' out ↔ _
  rw [in_range (b := .localBytes xs) src,in_range (b := .localBytes ys) dst]
  constructor
  · intro r; cases r; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

/-- The final state of the numbered byte assignments, including the
frame condition for every other block and for every untouched index. -/
structure Copied (old new : Store) (source target i j n : Nat) : Prop where
  distinct : source ≠ target
  frame : ∀ k, k ≠ target → new k = old k
  bytes : ∃ xs ys result, old source = some xs ∧ old target = some ys ∧
    new target = some result ∧ result.length = ys.length ∧
    ∀ k, result[k]? = if j ≤ k ∧ k < j+n then xs[i+(k-j)]? else ys[k]?

theorem copy (old : Store) (distinct : source ≠ target)
    (read : old source = some xs) (write : old target = some ys)
    (src : i+n ≤ xs.length) (dst : j+n ≤ ys.length)
    (run : Runs δ h (copyDataBlockBytes (.localBytes ys) j (.localBytes xs) i n)
      h' (.ok (.localBytes result))) :
    h' = h ∧ Copied old (update old target result) source target i j n := by
  obtain ⟨eq,out⟩ := (local_copy src dst).mp run
  have eqResult := DataBlock.localBytes_inj.mp (Except.ok.inj out)
  subst result
  have bound : j + (slice xs i n).length ≤ ys.length := by rwa [slice_length src]
  refine ⟨eq,distinct,fun _ ne => other _ _ ne,xs,ys,_,read,write,get_update ..,
    replace_length bound,?_⟩
  intro k
  rw [at_byte bound,slice_length src]
  split
  · simp [slice,show k-j < n by omega]
  · rfl

end Ecma262.Runtime.DataBlocks
