module

public import Ecma262.Grammar.TokenAudit.FastString.Escape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (Reads seq singleton)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {c : Config} {src rest ds : Source} {p q : CodePoint}

def hex (p : CodePoint) : Bool := HexDigit.contains [p.val]

theorem digit : lexical c .HexDigit (p::src) rest ↔ hex p ∧ src = rest := by
  rw [hex,List.contains_iff_mem]
  exact singleton_table rfl rfl

theorem digit_span (read : lexical c .HexDigit src rest) :
    ∃ p, src = p::rest ∧ hex p := by
  obtain ⟨xs,eq,mem⟩ := (TokenAudit.fixed (table := HexDigit) rfl).mp read
  have len : HexDigit.all (fun x => x.length == 1) := rfl
  have size := beq_iff_eq.mp (List.all_eq_true.mp len _ mem)
  rw [List.length_map,List.length_eq_one_iff] at size
  obtain ⟨p,rfl⟩ := size
  exact ⟨p,eq,List.contains_iff_mem.mpr mem⟩

private theorem pass : Reads c [.call .HexDigits [.pass .Sep]] src rest ↔
    lexical c .HexDigits src rest := by
  have eq : bindArgs c (fun _ => false) [.pass .Sep] = bindArgs c (fun _ => false) [] := by
    funext x; cases x <;> rfl
  exact ⟨Notation.call_change eq.symm,Notation.call_change eq⟩

private theorem last_digit : lexical c .HexDigits src rest ↔
    ∃ ds p, src = ds ++ p::rest ∧ hex p ∧
      (ds = [] ∨ lexical c .HexDigits src (p::rest)) := by
  constructor
  · intro h
    obtain ⟨r,_,m,_,ok,read,_⟩ := Notation.alternative_iff.mp h
    change r ∈ rulesHexDigits at m
    simp only [rulesHexDigits,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · obtain ⟨p,eq,good⟩ := digit_span read
      exact ⟨[],p,eq,good,.inl rfl⟩
    · obtain ⟨_,prev,last⟩ := (seq _).mp read
      obtain ⟨p,rfl,good⟩ := digit_span last
      obtain ⟨xs,parts⟩ := TriviaAudit.suffix prev
      exact ⟨xs,p,parts,good,.inr (pass.mp prev)⟩
    · contradiction
  · rintro ⟨ds,p,rfl,good,rfl|prev⟩
    · exact Notation.alternative_iff.mpr
        ⟨_,input [p],.head _,rfl,rfl,digit.mpr ⟨good,rfl⟩,rfl⟩
    · exact Notation.alternative_iff.mpr ⟨_,input (ds ++ [p]),.tail _ (.head _),
        by simp [input],
        rfl,(seq _).mpr ⟨_,pass.mpr prev,digit.mpr ⟨good,rfl⟩⟩,rfl⟩

private theorem digits : lexical c .HexDigits (ds ++ rest) rest ↔ ds ≠ [] ∧ ds.all hex := by
  rw [←List.reverse_reverse ds]
  generalize ds.reverse = back
  induction back generalizing rest with
  | nil =>
    rw [last_digit]
    constructor
    · rintro ⟨_,_,eq,_⟩
      have size := congrArg List.length eq
      simp at size;omega
    · simp
  | cons x xs ih =>
    rw [List.reverse_cons,last_digit]
    constructor
    · rintro ⟨ys,p,eq,h,more⟩
      rw [List.append_assoc] at eq
      obtain ⟨rfl,e⟩ := List.append_inj' (t₁ := x :: rest) eq rfl
      cases e
      have ok : xs.reverse.all hex := by
        rcases more with empty|prev
        · rw [empty]; rfl
        rw [List.append_assoc] at prev
        exact (ih.mp prev).2
      simp [h,show xs.all hex by simpa using ok]
    · rintro ⟨_,ok⟩
      rw [List.all_append,Bool.and_eq_true] at ok
      rw [List.append_assoc]
      refine ⟨xs.reverse,x,rfl,(Bool.and_eq_true_iff.mp ok.2).1,?_⟩
      by_cases empty : xs.reverse = []
      · exact .inl empty
      · exact .inr (ih.mpr ⟨empty,ok.1⟩)

theorem point : lexical c .CodePoint (ds ++ rest) rest ↔
    ds ≠ [] ∧ ds.all hex ∧ numeralValue 16 (ds.map Fin.val) ≤ 0x10ffff := by
  have off : Reads c [.call .HexDigits [.off .Sep]] (ds ++ rest) rest ↔
      lexical c .HexDigits (ds ++ rest) rest := by
    have eq : bindArgs c (fun _ => false) [.off .Sep] = bindArgs c (fun _ => false) [] := by
      funext x; cases x <;> rfl
    exact ⟨Notation.call_change eq.symm,Notation.call_change eq⟩
  have check : Condition.holds c (spelling (input ds)) .validPoint ↔
      numeralValue 16 (ds.map Fin.val) ≤ 0x10ffff := by
    rw [Notation.spelling_input]; exact decide_eq_true_iff
  constructor
  · intro h
    obtain ⟨r,part,m,eq,_,read,good⟩ := Notation.alternative_iff.mp h
    cases List.mem_singleton.mp (show r ∈ rulesCodePoint from m)
    have size : input ds = part := List.append_cancel_right (List.map_append.symm.trans eq)
    rw [←size] at good
    obtain ⟨ne,valid⟩ := digits.mp (off.mp read)
    exact ⟨ne,valid,check.mp good⟩
  · rintro ⟨ne,valid,ok⟩
    exact Notation.alternative_iff.mpr ⟨_,input ds,.head _,List.map_append,rfl,
      off.mpr (digits.mpr ⟨ne,valid⟩),check.mpr ok⟩

end Ecma262.Grammar.TokenAudit.FastString
