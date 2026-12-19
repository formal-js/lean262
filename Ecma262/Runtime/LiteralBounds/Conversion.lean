module

public import Ecma262.Runtime.LiteralBounds

@[expose] public section

namespace Ecma262.Runtime.LiteralBounds
open Grammar

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- A supplementary code point contributes two UTF-16 units. A source
surrogate is itself a BMP code point, contributing one unit, including
when two consecutive source surrogates form a pair after encoding. -/
def width (text : Source) :=
  text.length + (text.filter (fun p => 65536 ≤ p.val)).length

theorem width_eq (text : Source) : (text.flatMap UTF16.encode).length = width text := by
  induction text with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp only [width,List.length_cons,List.filter_cons,UTF16.encode]
    split <;> split <;> simp_all only [List.length_cons,List.length_nil,decide_eq_true_eq] <;> omega

theorem width_bounds (text : Source) :
    text.length ≤ width text ∧ width text ≤ 2 * text.length := by
  have := List.length_filter_le (fun p => decide (65536 ≤ p.val)) text
  unfold width
  omega

theorem units_iff (us : Units) :
    (∃ s, fromUnits us = some s) ↔ us.length < 2^53 := by
  unfold fromUnits
  split <;> simp_all

theorem units_value {us : Units} {s : JSString} :
    fromUnits us = some s ↔ us = s.val := by
  cases s
  unfold fromUnits
  split <;> simp_all
  intro h
  subst us
  omega

theorem encode_iff (points : Source) :
    (∃ s, fromUnits (points.flatMap UTF16.encode) = some s) ↔ width points < 2^53 := by
  rw [units_iff,width_eq]

theorem supplementary (n : Nat) (p : CodePoint) (high : 65536 ≤ p.val) :
    width (List.replicate n p) = 2*n := by
  have h : (List.replicate n p).filter (fun q => 65536 ≤ q.val) = List.replicate n p := by
    apply List.filter_eq_self.mpr
    intro q mem
    rw [(List.mem_replicate.mp mem).2]
    exact decide_eq_true high
  rw [width,h,List.length_replicate]
  omega

/-- A valid flag sequence has at most eight ASCII letters, hence fits
in the String type without any source length assumption. -/
theorem flags_bound {flags : Source} (h : RegExp.literalFlagsValid flags = true) :
    width flags = flags.length ∧ flags.length ≤ 8 := by
  obtain ⟨allowed,unique⟩ := Bool.and_eq_true_iff.mp h
  have sub : flags ⊆ ([100,103,105,109,115,117,118,121] : Source) :=
    fun _ mem => List.contains_iff_mem.mp (List.all_eq_true.mp allowed _ mem)
  have none : flags.filter (fun p => 65536 ≤ p.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p mem
    have member := sub mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨by rw [width,none]; rfl,(of_decide_eq_true unique).length_le_of_subset sub⟩

variable {literal : Node} {body flags : Source} {pattern mods : JSString}

theorem regExpLiteral_iff (read : RegExp.literalText literal = some (body,flags)) :
    literal.regExpLiteral = some (pattern,mods) ↔
      body.flatMap UTF16.encode = pattern.val ∧ flags.flatMap UTF16.encode = mods.val := by
  simp only [Node.regExpLiteral,read]
  cases h : fromUnits (body.flatMap UTF16.encode) <;>
    cases k : fromUnits (flags.flatMap UTF16.encode) <;>
    simp [← units_value,h,k]

theorem regExpLiteral_fits (read : RegExp.literalText literal = some (body,flags)) :
    (∃ pattern mods, literal.regExpLiteral = some (pattern,mods)) ↔
      width body < 2^53 ∧ width flags < 2^53 := by
  simp only [regExpLiteral_iff read,← encode_iff,units_value]
  constructor
  · rintro ⟨p,m,h,k⟩; exact ⟨⟨p,h⟩,⟨m,k⟩⟩
  · rintro ⟨⟨p,h⟩,⟨m,k⟩⟩; exact ⟨p,m,h,k⟩

theorem regExpEvaluation_eq (r : Realm) (h : literal.regExpLiteral = some (pattern,mods)) :
    regExpEvaluation r literal =
      (do return .object (← regExpCreate r (.string pattern) (.string mods))) := by
  simp [regExpEvaluation,h]

theorem regExpEvaluation_overflow (r : Realm) (read : RegExp.literalText literal = some (body,flags))
    (big : 2^53 ≤ width body) : regExpEvaluation r literal = required none := by
  have missing : literal.regExpLiteral = none := by
    cases h : literal.regExpLiteral with
    | none => rfl
    | some pair =>
      have bound := ((regExpLiteral_fits read).mp ⟨_,_,h⟩).1
      omega
  simp [regExpEvaluation,missing]

/-- TRV collapses source CRLF pairs, while retaining lone CR as one LF.
Record the lost units explicitly, even for a CR in the preceding chunk. -/
def crlfCount (afterCR : Bool) : Source → Nat
  | [] => 0
  | p :: rest =>
    (if afterCR && p.val == 10 then 1 else 0) + crlfCount (p.val == 13) rest

theorem raw_width (src : Source) (afterCR : Bool) :
    (Template.normalizeLines afterCR src).length + crlfCount afterCR src = width src := by
  rw [← width_eq]
  induction src generalizing afterCR with
  | nil => rfl
  | cons p ps ih =>
    rw [Template.normalizeLines,crlfCount,List.flatMap_cons,List.length_append]
    by_cases cr : p.val = 13
    · have one : (UTF16.encode p).length = 1 := by simp [UTF16.encode,cr]
      simp [cr,one,-List.length_flatMap]
      have := ih true
      omega
    · have no : (p.val == 13) = false := by simp [cr]
      simp only [cr,ite_false,no]
      split
      · rename_i lf
        have val := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lf).2
        have one : (UTF16.encode p).length = 1 := by simp [UTF16.encode,val]
        simp only [one]
        have := ih false
        omega
      · rename_i lf
        simp only [List.length_append]
        have := ih false
        omega

theorem raw_iff (src : Source) :
    (∃ s, fromUnits (Template.rawUnits src) = some s) ↔
      width src < 2^53 + crlfCount false src := by
  rw [units_iff,← raw_width src false]
  unfold Template.rawUnits
  omega

theorem tv_iff (token : Node) :
    (∃ s, tv token = some s) ↔
      ∃ us, Template.cookedUnits token = some us ∧ us.length < 2^53 := by
  unfold tv
  cases Template.cookedUnits token with
  | none => simp
  | some us =>
    simpa using units_iff us

theorem trv_iff (token : Node) :
    (∃ s, trv token = some s) ↔
      ∃ us, Template.rawComponent token = some us ∧ us.length < 2^53 := by
  unfold trv
  cases Template.rawComponent token with
  | none => simp
  | some us =>
    simpa using units_iff us

end Ecma262.Runtime.LiteralBounds
