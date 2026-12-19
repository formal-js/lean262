module

public import Ecma262.Grammar.TokenAudit.FastString.Special

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (seq singleton)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {src rest ds : Source} {p q a b d e : CodePoint} {n : Nat}

def Width (c : Config) (q p : CodePoint) (src : Source) (n : Nat) : Prop :=
  ∃ chunk tail : Source, src = chunk ++ tail ∧ chunk.length = n ∧
    ∀ r, lexical c (charNT q) (92::p::src) r ↔ tail = r

def hexWidth : Source → Option Nat
  | a::b::_ => if hex a && hex b then some 2 else none
  | _ => none

private def radix16 (n p : Nat) :=
  16 * n + (if p ≤ 57 then p-48 else if p ≤ 70 then p-55 else p-87)

/-- Values of overlarge numerals need never be constructed. Arbitrarily
many leading zeros remain permissible. -/
def within : Source → Nat → Bool
  | [],n => decide (n ≤ 0x10ffff)
  | p::ds,n => if n > 0x10ffff then false else within ds (radix16 n p.val)

private theorem lower (ds : Source) (n : Nat) :
    n ≤ (ds.map Fin.val).foldl radix16 n := by
  induction ds generalizing n with
  | nil => exact Nat.le_refl _
  | cons p ds ih =>
    rw [List.map_cons,List.foldl_cons]
    exact Nat.le_trans (by unfold radix16;omega) (ih _)

theorem within_iff : within ds 0 ↔ numeralValue 16 (ds.map Fin.val) ≤ 0x10ffff := by
  suffices ∀ n, within ds n ↔ (ds.map Fin.val).foldl radix16 n ≤ 0x10ffff from this 0
  intro n
  induction ds generalizing n with
  | nil => exact decide_eq_true_iff
  | cons p ds ih =>
    rw [within]
    split
    · rename_i high
      exact iff_of_false Bool.false_ne_true (fun small => Nat.not_lt_of_le
        (Nat.le_trans (lower _ _) small) high)
    · exact ih _

def unicodeWidth : Source → Option Nat
  | 123::tail =>
    let ds := tail.takeWhile hex
    if !ds.isEmpty && (tail.dropWhile hex).head? == some 125 then
      if within ds 0 then some (ds.length + 2)
      else none
    else none
  | a::b::d::e::_ => if hex a && hex b && hex d && hex e then some 4 else none
  | _ => none

private theorem hex_cons (ok : hex p) {body : List Atom} :
    TriviaAudit.Reads c (.call .HexDigit [] :: body) (p::src) rest ↔
    TriviaAudit.Reads c body src rest := by
  rw [seq]
  constructor
  · rintro ⟨_,read,later⟩
    cases (digit.mp read).2
    exact later
  · exact fun more => ⟨_,digit.mpr ⟨ok,rfl⟩,more⟩

private theorem four : lexical c .Hex4Digits (a::src) rest ↔
    TriviaAudit.Reads c [.call .HexDigit [],.call .HexDigit [],.call .HexDigit [],.call .HexDigit []]
      (a::src) rest := singleton rfl

theorem hex_width (quote : Quote q) (found : hexWidth src = some n) : Width c q 120 src n := by
  unfold hexWidth at found
  split at found <;> try contradiction
  rename_i a b tail
  split at found <;> try contradiction
  rename_i yes
  cases found
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨[a,b],tail,rfl,rfl,fun r => ?_⟩
  rw [x quote,hex_cons ha]
  exact digit.trans (and_iff_right hb)

private theorem fixed_width (quote : Quote q) (ha : hex a) (hb : hex b) (hd : hex d) (he : hex e) :
    lexical c (charNT q) (92::117::a::b::d::e::src) rest ↔ src = rest := by
  have ne : a ≠ 123 := by rintro rfl; contradiction
  rw [u quote]
  apply (or_iff_left ?_).trans
  · rw [four,hex_cons ha,hex_cons hb,hex_cons hd]
    exact digit.trans (and_iff_right he)
  · rintro ⟨_,eq,_⟩;exact ne (List.cons.inj eq).1

theorem tokenStop (h : ds.all hex) (rest : Source) :
    (ds ++ 125::rest).dropWhile hex = 125::rest := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,hps⟩ := Bool.and_eq_true_iff.mp h
    rw [List.cons_append,List.dropWhile_cons,ite_eq_left hp,ih hps]

theorem braced_width (quote : Quote q) (ne : ds ≠ []) (ok : ds.all hex)
    (valid : numeralValue 16 (ds.map Fin.val) ≤ 0x10ffff) :
    lexical c (charNT q) (92::117::123::(ds ++ 125::src)) rest ↔ src = rest := by
  rw [u quote]
  constructor
  · rintro (read|⟨xs,eq,_,good,_⟩)
    · rw [four,seq] at read
      obtain ⟨_,d,_⟩ := read
      exact False.elim (by have bad := (digit.mp d).1; contradiction)
    · have same := congrArg (List.dropWhile hex) (List.cons.inj eq).2
      rw [tokenStop ok,tokenStop good] at same
      exact (List.cons.inj same).2
  · rintro rfl;exact .inr ⟨ds,rfl,ne,ok,valid⟩

theorem unicode_width (quote : Quote q) (found : unicodeWidth src = some n) :
    Width c q 117 src n := by
  unfold unicodeWidth at found
  split at found
  · rename_i tail
    dsimp only at found
    split at found <;> try contradiction
    rename_i yes
    obtain ⟨nonempty,close⟩ := Bool.and_eq_true_iff.mp yes
    have ne : tail.takeWhile hex ≠ [] := by simpa using nonempty
    have split : ∃ rest, tail.dropWhile hex = 125::rest := by
      have eq := beq_iff_eq.mp close
      cases he : tail.dropWhile hex with
      | nil => rw [he] at eq; contradiction
      | cons x xs => rw [he] at eq;cases eq;exact ⟨_,rfl⟩
    obtain ⟨rest,suffix⟩ := split
    have parts : tail = tail.takeWhile hex ++ 125::rest :=
      by rw [←suffix,List.takeWhile_append_dropWhile]
    split at found <;> try contradiction
    rename_i valid
    cases found
    refine ⟨123::(tail.takeWhile hex ++ [125]),rest,?_,by simp,fun r => ?_⟩
    · simp only [List.cons_append,List.append_assoc,List.cons.injEq]
      exact ⟨True.intro,parts⟩
    · rw [parts]
      exact braced_width quote ne List.all_takeWhile (within_iff.mp valid)
  · rename_i a b d e tail _
    split at found <;> try contradiction
    rename_i yes
    cases found
    simp only [Bool.and_eq_true] at yes
    exact ⟨[a,b,d,e],tail,rfl,rfl,fun _ => fixed_width quote yes.1.1.1 yes.1.1.2 yes.1.2 yes.2⟩
  · contradiction

end Ecma262.Grammar.TokenAudit.FastString
