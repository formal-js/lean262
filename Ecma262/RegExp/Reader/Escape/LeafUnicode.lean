module

public import Ecma262.RegExp.Reader.Escape.LeafDigits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {ρ : Env} {ts rest part : Grammar.Stream} {r : Rule}

/-- A successful CharacterValue result, including its exact Unicode
bound. Lone surrogates are code points, not failures. -/
def Decoded (node : Node) := ∃ p : CodePoint, characterValue node = some p.val

def paired (a b : List Nat) : Option Nat := do
  return (← surrogatePoint (← readHex a) (← readHex b)).val

theorem joined {a b : List Nat} (readA : readHex a = some (numeralValue 16 a))
    (readB : readHex b = some (numeralValue 16 b))
    (lead : Condition.holds c a .lead = true) (trail : Condition.holds c b .trail = true) :
    ∃ p : CodePoint, paired a b = some p.val := by
  have ha : 55296 ≤ numeralValue 16 a ∧ numeralValue 16 a < 56320 := of_decide_eq_true lead
  have hb : 56320 ≤ numeralValue 16 b ∧ numeralValue 16 b < 57344 := of_decide_eq_true trail
  have size : numeralValue 16 a < 65536 ∧ numeralValue 16 b < 65536 := by omega
  let u : Unit16 := ⟨_,size.1⟩
  let v : Unit16 := ⟨_,size.2⟩
  have yes : UTF16.lead u ∧ UTF16.trail v := ⟨ha,hb⟩
  refine ⟨UTF16.pair u v yes,?_⟩
  simp only [paired,readA,readB,Option.bind_eq_bind,Option.bind_some]
  rw [surrogatePoint,dite_eq_left size];dsimp only;rw [dite_eq_left yes];rfl

private theorem pair_read (d : Chart.D c ρ
    [.chars [117],.call .HexLeadSurrogate [],.chars [92,117],.call .HexTrailSurrogate []] ts rest) :
    Decoded (.production .RegExpUnicodeEscapeSequence part ρ d.forest) := by
  cases d with
  | chars _ d =>
    cases d with
    | call memA _ subA lead d =>
      change _ ∈ rulesHexLeadSurrogate at memA
      cases List.mem_singleton.mp memA
      cases d with
      | chars _ d =>
        cases d with
        | call memB _ subB trail d =>
          cases d
          change _ ∈ rulesHexTrailSurrogate at memB
          cases List.mem_singleton.mp memB
          exact joined (four subA).1 (four subB).1 lead trail

private theorem whole (d : Chart.D c ρ [.call .HexDigits [.off .Sep]] (part ++ rest) rest)
    (guard : Condition.holds c (spelling part) .validPoint = true) (off : ρ .Sep = false) :
    ∃ p : CodePoint, readHex (spelling part) = some p.val := by
  obtain ⟨digits,pos,_⟩ := span_digits d rfl off
  have bound : numeralValue 16 (spelling part) ≤ 1114111 := of_decide_eq_true guard
  exact ⟨⟨_,Nat.lt_succ_of_le bound⟩,digits.read (by intro e;rw [e] at pos;contradiction)⟩

theorem unicode (mem : r ∈ productions c .RegExpUnicodeEscapeSequence)
    (d : Chart.D c ρ r.rhs ts rest) :
    Decoded (.production .RegExpUnicodeEscapeSequence part ρ d.forest) := by
  change _ ∈ rulesRegExpUnicodeEscapeSequence at mem
  simp only [rulesRegExpUnicodeEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair_read d
  all_goals
    cases d with
    | chars _ next =>
      cases next with
      | @call _ r _ _ digits _ _ _ mem _ sub guard tail =>
        first
        | (change _ ∈ rulesCodePoint at mem
           cases List.mem_singleton.mp mem
           cases tail with
           | chars _ tail => cases tail;exact whole sub guard rfl)
        | (change _ ∈ rulesHex4Digits at mem
           cases tail
           have h := four (ρ := ρ) (part := digits) (rest := rest) (c := c) (.call mem (by intro p b h; cases List.mem_singleton.mp mem;contradiction) sub guard .done)
           exact ⟨⟨_,Nat.lt_trans h.2 (by decide)⟩,h.1⟩)
        | (first | change _ ∈ rulesHexLeadSurrogate at mem | change _ ∈ rulesHexTrailSurrogate at mem |
             change _ ∈ rulesHexNonSurrogate at mem
           cases List.mem_singleton.mp mem
           cases tail
           have h := four sub
           exact ⟨⟨_,Nat.lt_trans h.2 (by decide)⟩,h.1⟩)

end Ecma262.RegExp.Reader.Leaf
