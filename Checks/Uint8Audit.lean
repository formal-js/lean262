import Ecma262.Runtime.Uint8Audit
import Checks.Uint8

namespace Checks.Uint8Audit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Uint8 Ecma262.Runtime.Uint8Audit
open Memory
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem digits_unambiguous (a : Alphabet) (d : Sextet) :
    asciiWhitespace (encodeDigit a d) = false ∧ encodeDigit a d ≠ 61 := by
  cases a <;> revert d <;> decide

theorem one (x : Octet) (strict : Bool) :
    let q := encodeChunk x 0 0
    decodeFinalBase64Chunk (.two q.a q.b) strict = some [x] := by
  cases strict
  · simp [decodeFinalBase64Chunk,decodeFullLengthBase64Chunk,encodeChunk,Fin.ext_iff]
    omega
  · exact Checks.Uint8.one_byte_strict x

theorem two (x y : Octet) (strict : Bool) :
    let q := encodeChunk x y 0
    decodeFinalBase64Chunk (.three q.a q.b q.c) strict = some [x,y] := by
  cases strict
  · simp [decodeFinalBase64Chunk,decodeFullLengthBase64Chunk,encodeChunk,Fin.ext_iff]
    omega
  · exact Checks.Uint8.two_bytes_strict x y

theorem scan_three (a : Alphabet) (mode : LastChunkHandling)
    (k len i : Nat) (rev : Bytes) (x y z : Octet) (tail : Units) (enough : 3 ≤ k) :
    let q := encodeChunk x y z
    scanBase64 a mode len k i {read := i,bytesRev := rev}
      (encodeDigit a q.a :: encodeDigit a q.b :: encodeDigit a q.c :: encodeDigit a q.d :: tail) =
    scanBase64 a mode len (k-3) (i+4) {read := i+4,bytesRev := z :: y :: x :: rev} tail := by
  have nonzero : k ≠ 0 := by omega
  have n1 : k ≠ 1 := by omega
  have n2 : k ≠ 2 := by omega
  dsimp only
  iterate 4 rw [scanBase64] <;>
    simp only [nonzero,n1,n2,(digits_unambiguous a _).1,(digits_unambiguous a _).2,
      Bool.false_eq_true,↓reduceIte,Checks.Uint8.alphabet_inverse]
  generalize q : encodeChunk x y z = chunk
  have dec := Checks.Uint8.decode_encode_chunk x y z
  rw [q] at dec
  cases chunk
  simp only [dec]

def encodingMode (unpadded : Bool) : LastChunkHandling := if unpadded then .loose else .strict

theorem scan_tail (a : Alphabet) (unpadded : Bool) (k len i : Nat) (rev xs : Bytes)
    (few : 0 < xs.length ∧ xs.length < 3) (cap : xs.length ≤ k) :
    scanBase64 a (encodingMode unpadded) len k i {read := i,bytesRev := rev}
      (toBase64 a unpadded xs) = ⟨len,rev.reverse ++ xs,false⟩ := by
  have nz : k ≠ 0 := by omega
  match xs with
  | [] => simp at few
  | [x] =>
    cases unpadded <;> simp only [encodingMode,Bool.false_eq_true,↓reduceIte,toBase64,List.cons_append,
      List.nil_append,scanBase64,nz,(digits_unambiguous a _).1,(digits_unambiguous a _).2,
      Checks.Uint8.alphabet_inverse,Scan.atEnd,Scan.padding,Scan.finish,
      show asciiWhitespace 61 = false by rfl, show skipAsciiWhitespace [61] = [61] by rfl,
      show skipAsciiWhitespace [] = [] by rfl,one]
    all_goals rfl
  | [x,y] =>
    have n1 : k ≠ 1 := by simp at cap;omega
    cases unpadded <;> simp only [encodingMode,Bool.false_eq_true,↓reduceIte,toBase64,List.cons_append,
      List.nil_append,scanBase64,nz,n1,(digits_unambiguous a _).1,(digits_unambiguous a _).2,
      Checks.Uint8.alphabet_inverse,Scan.atEnd,Scan.padding,Scan.finish,
      show asciiWhitespace 61 = false by rfl,show skipAsciiWhitespace [] = [] by rfl,two]
    all_goals rfl
  | _ :: _ :: _ :: _ => simp at few;omega

theorem scan_inverse (a : Alphabet) (unpadded : Bool) (xs rev : Bytes) (k i : Nat)
    (cap : xs.length ≤ k) :
    let text := toBase64 a unpadded xs
    scanBase64 a (encodingMode unpadded) (i + text.length) k i {read := i,bytesRev := rev} text =
      ⟨i + text.length,rev.reverse ++ xs,false⟩ := by
  match xs with
  | [] =>
    dsimp only
    rw [toBase64,scanBase64]
    rw [List.append_nil]
    split <;> rfl
  | [_] | [_,_] => exact scan_tail _ _ _ _ _ _ _ (by simp) cap
  | x :: y :: z :: tail =>
    dsimp only
    simp only [List.length_cons] at cap
    rw [toBase64]
    simp only [List.length_cons]
    rw [scan_three _ _ _ _ _ _ _ _ _ _ (by omega)]
    rw [show i + ((toBase64 a unpadded tail).length+1+1+1+1) =
      i+4 + (toBase64 a unpadded tail).length by omega]
    rw [scan_inverse a unpadded tail _ _ _ (by omega)]
    simp [List.reverse_cons]
termination_by structural xs

theorem base64_roundtrip (a : Alphabet) (unpadded : Bool) (xs : Bytes)
    (valid : (toBase64 a unpadded xs).length < 2^53) :
    fromBase64 ⟨toBase64 a unpadded xs,valid⟩ a (encodingMode unpadded) =
      ⟨(toBase64 a unpadded xs).length,xs,false⟩ := by
  have fits : xs.length ≤ 2^53-1 := by
    rw [base64_length] at valid
    unfold base64Length at valid
    split at valid <;> omega
  simpa only [fromBase64,Nat.zero_add,List.reverse_nil,List.nil_append] using
    scan_inverse a unpadded xs [] _ 0 fits

theorem hex_roundtrip (xs : Bytes) (valid : (toHex xs).length < 2^53) :
    fromHex ⟨toHex xs,valid⟩ = ⟨(toHex xs).length,xs,false⟩ := by
  have len := hex_length xs
  have fits : xs.length ≤ 2^53-1 := by omega
  have even : (2*xs.length) % 2 = 0 := by omega
  simp only [fromHex,even,ne_eq,not_true_eq_false,↓reduceIte,
    Checks.Uint8.scanHex_inverse xs [] _ 0 fits,Nat.zero_add,List.reverse_nil,List.nil_append,len]

variable {initial r : Realm} {h : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn o id opt : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- End-to-end lookup and call for any input and in-bounds local view. -/
theorem public_hex (installed : Installed r h) (typed : TypedConstructors.Record r h .u8)
    (a : Local h o) (fresh : h.objects id = none) (s : JSString) :
    let decoded := fromHex s a.length
    ∃ fn f, Runs dispatch h (get (r.typedProto .u8) (key "setFromHex")) h (.ok (.object fn)) ∧
      Runs dispatch h (call (.object fn) (.object o) [.string s]) f (completion id decoded) ∧
      f.objects id = some (returnedCell r decoded) ∧
      f.objects a.v.buffer = some (a.changed decoded.bytes) ∧
      ∀ j, j ≠ a.v.buffer → j ≠ id → f.objects j = h.objects j := by
  obtain ⟨fn,get,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) typed .setFromHex
  obtain ⟨f,rest⟩ := link.setHex (initial := initial) (opts := opts) (host := host)
    (policy := policy) a fresh (Checks.Uint8.hex_bound s _)
  exact ⟨fn,f,get,rest⟩

theorem public_base64 (installed : Installed r h) (typed : TypedConstructors.Record r h .u8)
    (a : Local h o) (blank : h.objects opt = none) (fresh : h.objects id = none)
    (ne : id ≠ opt) (s : JSString) :
    let decoded := fromBase64 s .standard .loose a.length
    ∃ fn f, Runs dispatch h (get (r.typedProto .u8) (key "setFromBase64")) h (.ok (.object fn)) ∧
      Runs dispatch h (call (.object fn) (.object o) [.string s]) f (completion id decoded) ∧
      f.objects id = some (returnedCell r decoded) ∧
      f.objects a.v.buffer = some (a.changed decoded.bytes) ∧
      ∀ j, j ≠ a.v.buffer → j ≠ id → j ≠ opt → f.objects j = h.objects j := by
  obtain ⟨fn,get,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) typed .setFromBase64
  obtain ⟨f,rest⟩ := link.setBase64 (initial := initial) (opts := opts) (host := host)
    (policy := policy) a blank fresh ne (Checks.Uint8.base64_bound .standard .loose s _)
  exact ⟨fn,f,get,rest⟩

theorem malformed_hex (link : Linked r h .setFromHex fn) (a : Local h o)
    (three : a.length = 3) (fresh : h.objects id = none) :
    ∃ f, Runs dispatch h (call (.object fn) (.object o) [.string (lit "00Ffgg")]) f
      (.error (.thrown (.object id))) ∧ f.objects id = some (syntaxCell r) ∧
      f.objects a.v.buffer = some (a.changed [0,255]) := by
  obtain ⟨f,run,ex,eff,_⟩ := link.setHex (initial := initial) (opts := opts) (host := host)
    (policy := policy) a fresh (Checks.Uint8.hex_bound (lit "00Ffgg") _)
  rw [three] at run ex eff
  exact ⟨f,run,ex,eff⟩

theorem full_hex (link : Linked r h .setFromHex fn) (a : Local h o)
    (two : a.length = 2) (fresh : h.objects id = none) :
    ∃ f, Runs dispatch h (call (.object fn) (.object o) [.string (lit "00Ffgg")]) f
      (.ok (.object id)) ∧ f.objects id = some (counts r ⟨4,[0,255],false⟩) ∧
      f.objects a.v.buffer = some (a.changed [0,255]) := by
  obtain ⟨f,run,ex,eff,_⟩ := link.setHex (initial := initial) (opts := opts) (host := host)
    (policy := policy) a fresh (Checks.Uint8.hex_bound (lit "00Ffgg") _)
  rw [two] at run ex eff
  exact ⟨f,run,ex,eff⟩

theorem malformed_base64 (link : Linked r h .setFromBase64 fn) (a : Local h o)
    (four : a.length = 4) (blank : h.objects opt = none) (fresh : h.objects id = none)
    (ne : id ≠ opt) :
    ∃ f, Runs dispatch h (call (.object fn) (.object o) [.string (lit "YWJjYQ==!")]) f
      (.error (.thrown (.object id))) ∧ f.objects id = some (syntaxCell r) ∧
      f.objects a.v.buffer = some (a.changed [97,98,99]) := by
  obtain ⟨f,run,ex,eff,_⟩ := link.setBase64 (initial := initial) (opts := opts) (host := host)
    (policy := policy) a blank fresh ne (Checks.Uint8.base64_bound .standard .loose (lit "YWJjYQ==!") _)
  rw [four] at run ex eff
  exact ⟨f,run,ex,eff⟩

end Checks.Uint8Audit
