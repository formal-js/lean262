import Ecma262.Runtime.Uint8

namespace Checks.Uint8
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Uint8

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096

theorem alphabet_inverse (alpha : Alphabet) (d : Sextet) :
    decodeDigit alpha (encodeDigit alpha d) = some d := by
  cases alpha <;> revert d <;> decide

theorem decode_encode_chunk (x y z : Octet) :
    decodeFullLengthBase64Chunk (encodeChunk x y z) = (x,y,z) := by
  simp only [decodeFullLengthBase64Chunk,encodeChunk,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem encode_decode_chunk (q : Chunk) :
    let (x,y,z) := decodeFullLengthBase64Chunk q
    encodeChunk x y z = q := by
  cases q
  simp only [decodeFullLengthBase64Chunk,encodeChunk,Chunk.mk.injEq,Fin.ext_iff]
  omega

theorem full_chunks_unique (x y z u v w : Octet)
    (same : encodeChunk x y z = encodeChunk u v w) : (x,y,z) = (u,v,w) := by
  rw [← decode_encode_chunk x y z,same,decode_encode_chunk]

theorem one_byte_strict (x : Octet) :
    let q := encodeChunk x 0 0
    decodeFinalBase64Chunk (.two q.a q.b) true = some [x] := by
  simp [decodeFinalBase64Chunk,decodeFullLengthBase64Chunk,encodeChunk,Fin.ext_iff]
  omega

theorem two_bytes_strict (x y : Octet) :
    let q := encodeChunk x y 0
    decodeFinalBase64Chunk (.three q.a q.b q.c) true = some [x,y] := by
  simp [decodeFinalBase64Chunk,decodeFullLengthBase64Chunk,encodeChunk,Fin.ext_iff]
  omega

theorem hex_digit_inverse (x : Fin 36) (h : x.val < 16) :
    NumericText.digitValue (digit x).val = x.val := by
  revert x
  decide

theorem hex_pair (x : Octet) :
    URI.hexPair (digit ⟨x.val / 16,by omega⟩) (digit ⟨x.val % 16,by omega⟩) = some x := by
  unfold URI.hexPair
  simp only [hex_digit_inverse ⟨x.val / 16,by omega⟩ (by simp; omega),
             hex_digit_inverse ⟨x.val % 16,by omega⟩ (by simp; omega)]
  split
  · simp only [Option.some.injEq,Fin.ext_iff]
    omega
  · omega

theorem scanHex_inverse (xs rev : Memory.Bytes) (limit i : Nat) (h : xs.length ≤ limit) :
    scanHex limit i rev (toHex xs) = ⟨i + 2*xs.length,rev.reverse ++ xs,false⟩ := by
  induction xs generalizing rev limit i with
  | nil =>
    cases limit <;> simp [scanHex,toHex]
  | cons x xs ih =>
    have pos : limit ≠ 0 := by simp at h; omega
    have len : xs.length ≤ limit-1 := by simp at h; omega
    rw [show toHex (x :: xs) = hexDigits x ++ toHex xs from rfl]
    simp only [hexDigits,List.cons_append,List.nil_append,scanHex,ite_eq_right pos,hex_pair]
    rw [ih _ _ _ len]
    simp [List.reverse_cons]
    omega

theorem rejects_vertical_tab :
    fromBase64 (lit "YQ==\x0b") .standard .loose = ⟨0,[],true⟩ := by rfl

theorem whitespace_within_padding :
    fromBase64 (lit " YQ =\n=  ") .standard .strict = ⟨9,[97],false⟩ := by rfl

theorem strict_overflow :
    fromBase64 (lit "YR==") .standard .strict = ⟨0,[],true⟩ ∧
    fromBase64 (lit "YR==") .standard .loose = ⟨4,[97],false⟩ := ⟨rfl,rfl⟩

theorem invalid_after_prefix :
    fromBase64 (lit "YWJjYQ==!") .standard .strict = ⟨4,[97,98,99],true⟩ := by rfl

theorem stop_before_padding :
    fromBase64 (lit "YWJj YQ= ") .standard .stopBeforePartial = ⟨4,[97,98,99],false⟩ := by rfl

theorem capacity :
    fromBase64 (lit "YWJj") .standard .loose 2 = ⟨0,[],false⟩ ∧
    fromBase64 (lit "YWJj!") .standard .loose 3 = ⟨4,[97,98,99],false⟩ ∧
    fromBase64 (lit "YQ!") .standard .loose 1 = ⟨0,[],true⟩ := ⟨rfl,rfl,rfl⟩

theorem url_alphabet :
    fromBase64 (lit "-_8=") .url .strict = ⟨4,[251,255],false⟩ ∧
    fromBase64 (lit "+/8=") .url .strict = ⟨0,[],true⟩ ∧
    toBase64 .url true [251,255] = (lit "-_8").val := ⟨rfl,rfl,rfl⟩

theorem odd_length_at_zero_capacity :
    fromHex (lit "abc") 0 = ⟨0,[],true⟩ ∧ fromHex (lit "zz") 0 = ⟨0,[],false⟩ := ⟨rfl,rfl⟩

theorem invalid_hex_after_prefix :
    fromHex (lit "00Ffgg") = ⟨4,[0,255],true⟩ := by rfl

def outputLength : FinalChunk → Nat
  | .two .. => 1
  | .three .. => 2

def pendingLength : Pending → Nat
  | .more c => outputLength c
  | _ => 0

theorem finish_bound (s : Scan) (c : FinalChunk) (n : Nat) (strict : Bool) :
    (s.finish n c strict).bytes.length ≤ s.bytesRev.length + outputLength c := by
  cases c <;> simp only [Scan.finish,decodeFinalBase64Chunk,outputLength] <;>
    split <;> simp [Scan.stop] <;> (rename_i h; split at h <;> simp_all <;> rw [← h] <;> simp)

theorem end_bound (s : Scan) (n : Nat) (mode : LastChunkHandling) :
    (s.atEnd n mode).bytes.length ≤ s.bytesRev.length + pendingLength s.pending := by
  unfold Scan.atEnd
  split
  · simp
  · simp [Scan.stop]
  · simp only [*,pendingLength]
    exact finish_bound _ _ _ _
  · simp [Scan.stop]

theorem padding_bound (s : Scan) (n : Nat) (mode : LastChunkHandling) (tail : Units) :
    (s.padding n mode tail).bytes.length ≤ s.bytesRev.length + pendingLength s.pending := by
  unfold Scan.padding
  split
  · simp only [*,pendingLength]
    split
    · simp [Scan.stop]
    · split
      · exact finish_bound _ _ _ _
      · simp [Scan.stop]
  · simp only [*,pendingLength]
    split
    · exact finish_bound _ _ _ _
    · simp [Scan.stop]
  · simp [Scan.stop]

theorem scan_bound (alphabet : Alphabet) (mode : LastChunkHandling) (len k i : Nat)
    (s : Scan) (xs : Units) (valid : pendingLength s.pending ≤ k) :
    (scanBase64 alphabet mode len k i s xs).bytes.length ≤ s.bytesRev.length + k := by
  induction xs generalizing s i k with
  | nil =>
    rw [scanBase64]
    split
    · simp [Scan.stop]
    · exact Nat.le_trans (end_bound s _ _) (Nat.add_le_add_left valid _)
  | cons u xs ih =>
    rw [scanBase64]
    split
    · simp [Scan.stop]
    · split
      · exact ih _ _ _ valid
      · split
        · exact Nat.le_trans (padding_bound s _ _ _) (Nat.add_le_add_left valid _)
        · split
          · simp [Scan.stop]
          · split
            · exact ih _ _ _ (Nat.zero_le _)
            · apply ih
              simp [pendingLength,outputLength]
              omega
            · split
              · simp [Scan.stop]
              · apply ih
                simp [pendingLength,outputLength]
                omega
            · split
              · simp [Scan.stop]
              · apply Nat.le_trans (ih _ _ _ (Nat.zero_le _))
                simp only [List.length_cons]
                simp [pendingLength,outputLength, *] at valid
                omega

theorem base64_bound (alpha : Alphabet) (mode : LastChunkHandling) (s : JSString) (k : Nat) :
    (fromBase64 s alpha mode k).bytes.length ≤ k := by
  simpa [fromBase64] using scan_bound alpha mode s.val.length k 0 {} s.val (Nat.zero_le k)

theorem scanHex_bound (xs : Units) (rev : Memory.Bytes) (k i : Nat) :
    (scanHex k i rev xs).bytes.length ≤ rev.length + k := by
  match xs with
  | [] | [_] => cases k <;> simp [scanHex]
  | x :: y :: tail =>
    rw [scanHex]
    split
    · simp
    · split
      · simp
      · apply Nat.le_trans (scanHex_bound tail _ _ _)
        simp only [List.length_cons]
        omega
termination_by structural xs

theorem hex_bound (s : JSString) (k : Nat) : (fromHex s k).bytes.length ≤ k := by
  unfold fromHex
  split
  · exact Nat.zero_le _
  · simpa using scanHex_bound s.val [] k 0

end Checks.Uint8
