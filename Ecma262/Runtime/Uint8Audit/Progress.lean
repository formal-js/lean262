module

public import Ecma262.Runtime.Uint8Audit.Store

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Uint8 Memory
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2200

/-- A partial return (including every failure) can commit only whole
Base64 quanta. Even with arbitrary valid whitespace, nonempty output is
strictly shorter than the input counted as read. -/
structure Progress (len : Nat) (result : DecodeResult) : Prop where
  read : result.read ≤ len
  written : result.bytes.length = 0 ∨ result.bytes.length < result.read
  whole : result.syntaxError = true ∨ result.read < len → result.bytes.length % 3 = 0

def chunkWidth : FinalChunk → Nat
  | .two .. => 2
  | .three .. => 3

def width : Pending → Nat
  | .empty => 0
  | .one _ => 1
  | .more chunk => chunkWidth chunk

structure Invariant (i : Nat) (s : Scan) : Prop where
  read : s.read ≤ i
  written : s.bytesRev.length = 0 ∨ s.bytesRev.length < s.read
  pending : s.bytesRev.length + width s.pending ≤ i
  whole : s.bytesRev.length % 3 = 0

variable {i n : Nat} {s : Scan} {c : FinalChunk} {strict : Bool}

theorem Invariant.stop (ok : Invariant i s) (h : i ≤ n) (bad : Bool) :
    Progress n (s.stop bad) :=
  ⟨Nat.le_trans ok.read h,by simpa only [Scan.stop,List.length_reverse] using ok.written,
    fun _ => by simpa only [Scan.stop,List.length_reverse] using ok.whole⟩

theorem final_width {xs : Bytes} (good : decodeFinalBase64Chunk c strict = some xs) :
    xs.length + 1 = chunkWidth c := by
  cases c <;> simp only [decodeFinalBase64Chunk] at good <;>
    split at good <;> cases good <;> rfl

theorem Invariant.finish (ok : Invariant i s) (h : i ≤ n)
    (more : s.pending = .more c) (strict : Bool) : Progress n (s.finish n c strict) := by
  unfold Scan.finish
  split
  · rename_i xs good
    have width := final_width good
    have space := ok.pending
    rw [more,Uint8Audit.width] at space
    refine ⟨Nat.le_refl _,Or.inr ?_,?_⟩
    · simp only [List.length_append,List.length_reverse]; omega
    · simp
  · exact ok.stop h _

theorem Invariant.ended (ok : Invariant i s) (h : i ≤ n) (m : LastChunkHandling) :
    Progress n (s.atEnd n m) := by
  unfold Scan.atEnd
  split
  · have a := ok.read
    have b := ok.written
    exact ⟨Nat.le_refl _,by simp only [List.length_reverse];omega,by simp⟩
  · exact ok.stop h _
  · exact ok.finish h (by assumption) _
  · exact ok.stop h _

theorem Invariant.pad (ok : Invariant i s) (h : i ≤ n) (m : LastChunkHandling) (tail : Units) :
    Progress n (s.padding n m tail) := by
  unfold Scan.padding
  dsimp only
  split
  · split
    · exact ok.stop h _
    · split
      · exact ok.finish h (by assumption) _
      · exact ok.stop h _
  · split
    · exact ok.finish h (by assumption) _
    · exact ok.stop h _
  · exact ok.stop h _

theorem scan_progress (a : Alphabet) (m : LastChunkHandling) (k : Nat) (xs : Units)
    (h : i + xs.length = n) (ok : Invariant i s) :
    Progress n (scanBase64 a m n k i s xs) := by
  induction xs generalizing s i k with
  | nil =>
    rw [scanBase64]
    split
    · exact ok.stop (by omega) _
    · exact ok.ended (by omega) _
  | cons u xs ih =>
    simp only [List.length_cons] at h
    have next : i+1 + xs.length = n := by omega
    have room : i ≤ n := by omega
    rw [scanBase64]
    split
    · exact ok.stop room _
    · split
      · exact ih _ next ⟨Nat.le.step ok.read,ok.written,Nat.le.step ok.pending,ok.whole⟩
      · split
        · exact ok.pad room _ _
        · split
          · exact ok.stop room _
          · have pending := ok.pending
            split
            · apply ih _ next
              refine ⟨Nat.le.step ok.read,ok.written,?_,ok.whole⟩
              simp only [*,width] at pending ⊢
              omega
            · apply ih _ next
              refine ⟨Nat.le.step ok.read,ok.written,?_,ok.whole⟩
              simp only [*,width,chunkWidth] at pending ⊢
              omega
            · split
              · exact ok.stop room _
              · apply ih _ next
                refine ⟨Nat.le.step ok.read,ok.written,?_,ok.whole⟩
                simp only [*,width,chunkWidth] at pending ⊢
                omega
            · split
              · exact ok.stop room _
              · apply ih _ next
                have whole := ok.whole
                simp only [*,width,chunkWidth] at pending
                refine ⟨Nat.le_refl _,Or.inr ?_,?_,?_⟩ <;>
                  simp only [List.length_cons,width] <;> omega

theorem base64_progress (a : Alphabet) (m : LastChunkHandling) (s : JSString) (k : Nat) :
    Progress s.val.length (fromBase64 s a m k) :=
  scan_progress a m k s.val (Nat.zero_add _) ⟨Nat.le_refl _,.inl rfl,Nat.le_refl _,rfl⟩

theorem hex_progress_aux (xs : Units) (rev : Bytes) (k i : Nat) (ok : 2 * rev.length = i) :
    let result := scanHex k i rev xs
    2 * result.bytes.length = result.read ∧ result.read ≤ i + xs.length := by
  match xs with
  | [] | [_] => cases k <;> simp [scanHex,ok]
  | a :: b :: rest =>
    dsimp only
    rw [scanHex]
    split
    · simp [ok]
    · split
      · simp [ok]
      · rename_i x _
        have next := hex_progress_aux rest (x :: rev) (k-1) (i+2) (by simp;omega)
        exact ⟨next.1,Nat.le_trans next.2 (by simp;omega)⟩
termination_by structural xs

theorem hex_progress (s : JSString) (k : Nat) :
    let result := fromHex s k
    2 * result.bytes.length = result.read ∧ result.read ≤ s.val.length := by
  unfold fromHex
  split
  · exact ⟨rfl,Nat.zero_le _⟩
  · simpa using hex_progress_aux s.val [] k 0 rfl

def Exact (n : Nat) := n < 2^53 ∧ (Number.ofInt n).intForBits = (n : Int)

theorem exact (n : Nat) (small : n < 2^53) : Exact n := by
  obtain ⟨m,eq⟩ := Index.representable n (Nat.le_of_lt small)
  refine ⟨small,?_⟩
  rw [Index.exact_integer eq,Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
  rfl

theorem base64_exact (a : Alphabet) (m : LastChunkHandling) (s : JSString) (k : Nat) :
    let result := fromBase64 s a m k
    Exact result.read ∧ Exact result.bytes.length ∧ result.bytes.length < 2^53-1 := by
  obtain ⟨high,fewer,_⟩ := base64_progress a m s k
  have valid := s.property
  exact ⟨exact _ (by omega),exact _ (by omega),by omega⟩

theorem hex_exact (s : JSString) (k : Nat) :
    let result := fromHex s k
    Exact result.read ∧ Exact result.bytes.length ∧ result.bytes.length < 2^53-1 := by
  obtain ⟨eq,high⟩ := hex_progress s k
  have valid := s.property
  exact ⟨exact _ (by omega),exact _ (by omega),by omega⟩

end Ecma262.Runtime.Uint8Audit
