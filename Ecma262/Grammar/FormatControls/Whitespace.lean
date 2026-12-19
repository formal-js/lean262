module

public import Ecma262.Grammar.FormatControls.Category

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.FormatControls
open RegExp.Property.Data (categoryAlias category)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The table in §White Space adds four code points to the general
category Zs. The Unicode binary property White_Space is not used. -/
def spaceSeparator (n : Nat) : Bool :=
  ((categoryAlias (RegExp.Property.Data.spelling "Zs") >>= category).map (· n)).getD false

def White (p : CodePoint) : Prop :=
  p.val = 9 ∨ p.val = 11 ∨ p.val = 12 ∨ p.val = 65279 ∨ spaceSeparator p.val = true

theorem space_agreement (p : CodePoint) : spaceSeparator p.val = Class.space.accepts p := by
  change [(32,32), (160,160), (5760,5760), (8192,8202), (8239,8239), (8287,8287),
    (12288,12288)].any (fun (a,b) => decide (a ≤ p.val ∧ p.val ≤ b)) = _
  apply Bool.eq_iff_iff.mpr
  simp [Class.accepts]
  omega

/-- Raw characters that can never be an ASCII delimiter, backslash,
or line terminator in any of the four enclosing lexical contexts. -/
def Plain (p : CodePoint) : Prop :=
  (p.val = 9 ∨ p.val = 11 ∨ p.val = 12 ∨ p.val = 32 ∨ 127 < p.val) ∧
    p.val ≠ 8232 ∧ p.val ≠ 8233

theorem IsFormat.plain {p : CodePoint} (cf : IsFormat p) : Plain p :=
  let h := facts cf
  ⟨.inr (.inr (.inr (.inr h.1))),h.2.1,h.2.2.1⟩

theorem White.plain {p : CodePoint} (w : White p) : Plain p := by
  simp [White,space_agreement,Class.accepts] at w
  unfold Plain
  omega

theorem format_white {p : CodePoint} (cf : IsFormat p) : White p ↔ p.val = 65279 := by
  obtain ⟨high,_,_,no,_⟩ := facts cf
  simp only [White,space_agreement,no,Bool.false_eq_true,or_false]
  omega

def whitePoints : List Nat :=
  [9,11,12,32,160,5760,8192,8193,8194,8195,8196,8197,8198,8199,8200,8201,8202,
    8239,8287,12288,65279]

theorem white_iff (p : CodePoint) : White p ↔ p.val ∈ whitePoints := by
  simp [White,whitePoints,space_agreement,Class.accepts]
  omega

private theorem no_id : whitePoints.all (fun n => !ID_Start n && !ID_Continue n) = true := by
  decide +kernel

theorem White.no_identifier {p : CodePoint} (w : White p) :
    ID_Start p.val = false ∧ ID_Continue p.val = false := by
  simpa only [Bool.and_eq_true,Bool.not_eq_true'] using
    List.all_eq_true.mp no_id p.val ((white_iff p).mp w)

theorem Plain.no_line {p : CodePoint} (ok : Plain p) : containsLT [p] = false := by
  simp [containsLT]
  unfold Plain at ok
  omega

private theorem exact_recognition {tail rest : Source} (p : CodePoint)
    (d : lexical c .WhiteSpace (p :: tail) rest) : White p ∧ rest = tail := by
  obtain ⟨d⟩ := d
  generalize eq : input (p :: tail) = ts at d
  cases d with
  | @call _ rule _ _ part more _ _ member _ sub _ next =>
    cases next
    have one : White p ∧ input rest = input tail := by
      change rule ∈ rulesWhiteSpace at member
      simp only [rulesWhiteSpace,List.mem_cons,List.not_mem_nil,or_false] at member
      generalize e : part ++ input rest = entire at eq sub
      rcases member with rfl|rfl|rfl|rfl|rfl
      all_goals cases sub
      case char accepted last =>
        cases last
        simp [input] at eq
        exact ⟨by rw [eq.1]; simp only [White,space_agreement]; exact .inr (.inr (.inr (.inr accepted))),
          eq.2.symm⟩
      all_goals
        rename_i h last
        cases last
        obtain ⟨x,rfl,h⟩ := List.map_eq_singleton_iff.mp h
        change input (p :: tail) = input [x] ++ input rest at eq
        simp [input] at eq
        exact ⟨by rw [eq.1]; unfold White; omega,eq.2.symm⟩
    have h := congrArg (List.flatMap Token.text) one.2
    exact ⟨one.1,by simpa [input,List.flatMap_map] using h⟩

theorem white_lexical (c : Config) (p : CodePoint) (tail rest : Source) :
    lexical c .WhiteSpace (p :: tail) rest ↔ White p ∧ rest = tail := by
  refine ⟨exact_recognition p,?_⟩
  rintro ⟨white,rfl⟩
  rw [White,space_agreement] at white
  rcases white with tab|vt|ff|bom|space
  · exact ⟨Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [p]) (by simp [tab]) .done) rfl .done⟩
  · exact ⟨Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.chars (ps := [p]) (by simp [vt]) .done) rfl .done⟩
  · exact ⟨Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) (.chars (ps := [p]) (by simp [ff]) .done) rfl .done⟩
  · exact ⟨Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
      (.chars (ps := [p]) (by simp [bom]) .done) rfl .done⟩
  · exact ⟨Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (.char space .done) rfl .done⟩

theorem space_white : White 32 := (white_iff _).mpr (by decide)

end Ecma262.Grammar.FormatControls
