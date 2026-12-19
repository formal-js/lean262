module

public import Ecma262.Runtime.DataBlocks.Shared
public import Ecma262.Runtime.Laws

@[expose] public section

namespace Ecma262.Runtime.DataBlocks
open Memory (Bytes)
variable {δ : Dispatch} {h h' : Heap} {out : Outcome α}

/-- Consecutive occurrences, in the order of the byte loop. Each
unordered write carries the exact singleton chosen by its own read. -/
def pairEvents (src i dst j : Nat) : List Nat → Bytes → List MemoryEntry
  | k :: ks, x :: xs =>
    readEntry src (i+k) x :: writeEntry dst (j+k) x :: pairEvents src i dst j ks xs
  | _, _ => []

def transfer (src i dst j : Nat) (indices : List Nat) (tail : Program α) : Program α := do
  for k in indices do
    let bs ← Program.issue (.recordRead ⟨src,i+k,1⟩ false true)
    Program.issue (.recordWrite ⟨dst,j+k,1⟩ .unordered true bs)
  tail

theorem transfer_iff (src i dst j : Nat) (indices : List Nat) (tail : Program α) :
    Runs δ h (transfer src i dst j indices tail) h' out ↔
      ∃ chosen : Bytes, chosen.length = indices.length ∧
        Runs δ (emit h (pairEvents src i dst j indices chosen)) tail h' out := by
  induction indices generalizing h with
  | nil => simp [pairEvents,emit_nil]; rfl
  | cons k ks ih =>
    unfold transfer
    simp only [List.forIn_cons]
    refine (read_byte _ _ _).trans ?_
    constructor
    · rintro ⟨x,read⟩
      have rest := (write_byte _ _ _ _).mp read
      obtain ⟨xs,len,run⟩ := (ih).mp rest
      rw [emit_add,emit_add] at run
      exact ⟨x::xs,congrArg Nat.succ len,run⟩
    · rintro ⟨_|⟨x,xs⟩,len,run⟩
      · contradiction
      refine ⟨x,(write_byte _ _ _ _).mpr ((ih).mpr ⟨xs,Nat.succ.inj len,?_⟩)⟩
      rw [emit_add,emit_add]
      exact run

theorem shared_copy {src dst i j n fromSize toSize : Nat}
    (distinct : src ≠ dst) (read : i+n ≤ fromSize) (write : j+n ≤ toSize) :
    Runs δ h (copyDataBlockBytes (.shared dst toSize) j (.shared src fromSize) i n) h' result ↔
      ∃ chosen : Bytes, chosen.length = n ∧
        h' = emit h (pairEvents src i dst j (List.range n) chosen) ∧
        result = .ok (.shared dst toSize) := by
  change Runs δ h (do
      rangeTest (.shared src fromSize) i n
      rangeTest (.shared dst toSize) j n
      if src = dst then return ← required none
      transfer src i dst j (List.range n) (.done (.shared dst toSize))) h' result ↔ _
  rw [in_range (b := .shared src fromSize) read,in_range (b := .shared dst toSize) write,
    ite_eq_right distinct]
  change Runs δ h (transfer src i dst j (List.range n) (.done (.shared dst toSize))) h' result ↔ _
  rw [transfer_iff,List.length_range]
  constructor
  · rintro ⟨xs,len,r⟩
    cases r
    exact ⟨xs,len,rfl,rfl⟩
  · rintro ⟨xs,len,rfl,rfl⟩
    exact ⟨xs,len,.done⟩

def readEvents (src i : Nat) : List Nat → Bytes → List MemoryEntry
  | k :: ks, x :: xs => readEntry src (i+k) x :: readEvents src i ks xs
  | _, _ => []

def fetch (src i k : Nat) : Program (Fin 256) := do
  let bs ← Program.issue (.recordRead ⟨src,i+k,1⟩ false true)
  required bs.head?

theorem fetch_loop (src i : Nat) (indices : List Nat) (acc : Bytes) (tail : Bytes → Program α) :
    Runs δ h (Program.bind (List.mapM.loop (fetch src i) indices acc) tail) h' out ↔
      ∃ chosen : Bytes, chosen.length = indices.length ∧
        Runs δ (emit h (readEvents src i indices chosen)) (tail (acc.reverse ++ chosen)) h' out := by
  induction indices generalizing h acc with
  | nil => simp [readEvents,emit_nil,List.mapM.loop]; rfl
  | cons k ks ih =>
    rw [List.mapM.loop]
    refine (read_byte _ _ _).trans ?_
    constructor
    · rintro ⟨x,r⟩
      cases r with
      | step cmd rest =>
        obtain ⟨rfl,rfl⟩ := evidence cmd
        obtain ⟨xs,len,run⟩ := (ih (x::acc)).mp rest
        rw [emit_add] at run
        refine ⟨x::xs,congrArg Nat.succ len,?_⟩
        simpa [readEvents] using run
    · rintro ⟨_|⟨x,xs⟩,len,run⟩
      · contradiction
      refine ⟨x,.step .resolve ((ih (x::acc)).mpr ⟨xs,Nat.succ.inj len,?_⟩)⟩
      rw [emit_add]
      simpa [readEvents] using run

theorem from_shared {src i j n fromSize : Nat} {ys : Bytes}
    (read : i+n ≤ fromSize) (write : j+n ≤ ys.length) :
    Runs δ h (copyDataBlockBytes (.localBytes ys) j (.shared src fromSize) i n) h' result ↔
      ∃ chosen : Bytes, chosen.length = n ∧
        h' = emit h (readEvents src i (List.range n) chosen) ∧
        result = .ok (.localBytes (replaceBytes ys j chosen)) := by
  let finish : Bytes → Program DataBlock := fun bs => .done (.localBytes (replaceBytes ys j bs))
  change Runs δ h (do
      rangeTest (.shared src fromSize) i n
      rangeTest (.localBytes ys) j n
      Program.bind (List.mapM.loop (fetch src i) (List.range n) []) finish) h' result ↔ _
  rw [in_range (b := .shared src fromSize) read,in_range (b := .localBytes ys) write]
  refine (fetch_loop src i (List.range n) [] finish).trans ?_
  rw [List.length_range]
  constructor
  · rintro ⟨xs,len,r⟩
    cases r
    exact ⟨xs,len,rfl,rfl⟩
  · rintro ⟨xs,len,rfl,rfl⟩
    exact ⟨xs,len,.done⟩

end Ecma262.Runtime.DataBlocks
