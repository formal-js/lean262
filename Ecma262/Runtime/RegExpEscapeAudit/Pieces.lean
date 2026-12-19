module

public import Ecma262.Runtime.RegExpEscapeAudit.Algorithm

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open RegExp RegExp.Escape UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- Per-code-point UTF-16 shapes. The source column is the exact
sequence consumed by UTF16.scan. An astral point occupies two units
in both columns. An isolated surrogate requires six in the output. -/
inductive Piece : Units → Units → Prop
  | raw {u : Unit16} (plain : u.val < 55296 ∨ 57344 ≤ u.val) (free : u.val ≠ 92) :
      Piece [u] [u]
  | pair {u v : Unit16} (valid : lead u ∧ trail v) : Piece [u,v] [u,v]
  | escaped {u b : Unit16}
      (ascii : b.val < 128) (notHex : b.val ≠ 120 ∧ b.val ≠ 117)
      (meaning : Grammar.characterEscape b.val = u.val) : Piece [u] [92,b]
  | byte {u : Unit16} (small : u.val ≤ 255) : Piece [u] (byteEscape u.val)
  | unicode (u : Unit16) : Piece [u] (JSON.unicodeEscape u)

variable {p : CodePoint} {u v : Unit16} {src out tail : Units} {first : Bool}

theorem syntax_byte (yes : delimiter p = true) :
    p.val ≤ 127 ∧ Grammar.characterEscape p.val = p.val := by
  have old := (delimiter_range yes).1
  simp [delimiter,Grammar.SyntaxCharacter] at yes
  refine ⟨old,?_⟩
  unfold Grammar.characterEscape
  split <;> omega

theorem bmp (p : CodePoint) (small : p.val < 65536) :
    encode p = [⟨p.val,small⟩] := by simp [encode,small]

private theorem fallback (free : delimiter p = false) (ok : protect p = false) :
    Piece (encode p) (encode p) := by
  have slash : p.val ≠ 92 := by simp [delimiter,Grammar.SyntaxCharacter] at free; exact free.1.2.2.1
  have scalar : p.val < 55296 ∨ 57344 ≤ p.val := by simp [protect] at ok; omega
  unfold encode
  split
  · exact .raw scalar slash
  · exact .pair (by unfold lead trail; dsimp; omega)

private theorem ordinary_piece (p : CodePoint) :
    Piece (encode p) (encodeForRegExpEscape p) := by
  rw [encode_eq]
  cases yes : delimiter p with
  | true =>
    obtain ⟨ascii,meaning⟩ := syntax_byte yes
    obtain ⟨_,u,x,_⟩ := delimiter_range yes
    rw [bmp p (by omega),ite_eq_left rfl]
    exact .escaped (by dsimp;omega) ⟨x,u⟩ meaning
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    cases ok : Escape.control p.val with
    | some b =>
      obtain ⟨_,small,member⟩ := control_range ok
      have meaning := ((table (c := {})).mp ok).2
      rw [bmp p (by omega)]
      simp at member
      exact .escaped (by omega) (by omega) meaning
    | none =>
      simp only
      cases prot : protect p
      · exact fallback yes prot
      have bound := (protect_range prot ok).2
      rw [bmp _ bound,ite_eq_left rfl]
      split
      · exact .byte (by assumption)
      · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
        exact .unicode _

theorem piece (first : Bool) (p : CodePoint) : Piece (encode p) (emit first p) := by
  unfold emit
  split
  next yes =>
    have small := (first_range (Bool.and_eq_true_iff.mp yes).2).2
    rw [bmp p (by omega)]
    exact .byte small
  · exact ordinary_piece p

theorem lone (bad : lead u ∨ trail u) (first : Bool) :
    emit first (single u) = JSON.unicodeEscape u := by
  have range : 55296 ≤ (single u).val ∧ (single u).val < 57344 := by
    unfold lead trail at bad
    simp [single]; omega
  have letter : initialAlphaNumeric (single u) = false := by
    rw [Bool.eq_false_iff]; intro h
    have := first_range h
    omega
  have no : delimiter (single u) = false := by
    rw [Bool.eq_false_iff]; intro h
    have := delimiter_range h
    omega
  have row : Escape.control (single u).val = none := by
    unfold Escape.control
    split <;> first | rfl | omega
  have guarded : protect (single u) = true := by simp [protect,range]
  simp [emit,letter,encode_eq,no,row,guarded,show ¬(single u).val ≤ 255 by omega,encode_single]

theorem astral (valid : lead u ∧ trail v) (first : Bool) :
    emit first (UTF16.pair u v valid) = [u,v] := by
  have res := piece first (UTF16.pair u v valid)
  rw [encode_pair] at res
  generalize emit first (UTF16.pair u v valid) = output at res ⊢
  cases res
  rfl

theorem Piece.size (piece : Piece src out) :
    1 ≤ src.length ∧ src.length ≤ out.length ∧ out.length ≤ src.length * 6 := by
  cases piece <;> simp [byteEscape,JSON.unicodeEscape]

theorem Piece.scalar (piece : Piece src out) (ok : JSON.Quote.ScalarText tail) :
    JSON.Quote.ScalarText (out ++ tail) := by
  cases piece with
  | raw plain _ => exact JSON.Quote.single_ok _ plain ok
  | pair valid => exact JSON.Quote.pair_ok _ _ valid ok
  | escaped ascii _ _ =>
    exact JSON.Quote.single_ok _ (by decide) (JSON.Quote.single_ok _ (by omega) ok)
  | byte small =>
    have bounded (n : Nat) : (hex n).val < 55296 ∨ 57344 ≤ (hex n).val := by
      rw [hex_unit]
      exact .inl (Nat.lt_trans (JSON.Quote.hex_small _) (by decide))
    exact JSON.Quote.single_ok 92 (by decide) (JSON.Quote.single_ok 120 (by decide)
      (JSON.Quote.single_ok _ (bounded _) (JSON.Quote.single_ok _ (bounded _) ok)))
  | unicode u => exact JSON.Quote.escape_ok u ok

end Ecma262.Runtime.RegExpEscapeAudit
