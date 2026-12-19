module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Quantified
public import Ecma262.RegExp.Reader.Escape.Mixed.Alternating

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed
open Grammar PatternGrammar Mixed.Segments
open Mixed (sequence Admits points emit Nonuniform)
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {flags : JSString} {node : Node}

theorem boundary {src : JSString} (h : Flags flags) (ok : Admits src.val) (mixed : Nonuniform src.val)
    (valid : Ready (bmp src flags node)) (budget : Nat) :
    (displayPattern (bmp src flags node) budget).isSome = true ↔ (src.val.flatMap emit).length < 2^53 := by
  constructor
  · intro pass
    obtain ⟨_,out,mem,good⟩ := (displayPattern_iff ..).mp pass
    change out ∈ candidates src none at mem
    have pos : src.val.isEmpty = false := by simp [mixed.ne]
    rw [candidates,Mixed.no_run mixed,List.append_nil,pointwise,pos,Mixed.propose_eq ok] at mem
    rcases List.mem_cons.mp mem with rfl|other
    · rw [Mixed.Printed.unchanged h.valid ok good.1]
      exact out.property
    obtain ⟨xs,member,eq⟩ := List.mem_filterMap.mp other
    have size : xs.length < 2^53 := by
      rw [fromUnits] at eq
      split at eq <;> first | assumption | contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact size
    · exact Nat.lt_of_le_of_lt (Mixed.uniform_bound ok) size
  · intro size
    have pass := chosen h ok valid.parsed mixed.ne size budget
    exact Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [pass];rfl)

namespace Compact
open Mixed (separators separator_input separator_expansion lexical_piece body_more Simple)
open Mixed.Compact (expanded output units_length scanned points_eq compactText expanded_segments compact_segments runs)
open Slashes (braces numeral numeral_ok)

theorem printable (h : Flags flags) (n : Nat) (small : n < 2^53) : Escape.literal (output n small) flags := by
  apply Printable.lexical _ h.valid
  rw [scanned]
  have ord : Printable.Body (braces (numeral n)) := by
    have tail {ds : Source} (ok : Slashes.Decimal ds) :
        Printable.Sequence (Printable.Piece false) ds := by
      have char {p : CodePoint} (d : Slashes.Digit p) : Printable.Piece false [p] := by
        unfold Slashes.Digit at d
        exact .plain p (by simp [Printable.NonTerminator]; omega) (by simp;omega) (by simp)
      induction ok with
      | one d => exact .snoc .nil (char d)
      | more _ d ih => exact .snoc ih (char d)
    exact ⟨[123],_,rfl,.plain 123 (by decide) (by decide) (by decide),
      .snoc (tail (numeral_ok n).1) (.plain 125 (by decide) (by decide) (by simp))⟩
  exact body_more (lexical_piece (p := 8232) (by unfold Simple;decide))
    (body_more (lexical_piece (p := 8233) (by unfold Simple;decide)) ord)

abbrev inputSource (n : Nat) (small : n+2 < 2^53) := Mixed.Compact.source n small

theorem recovered (h : Flags flags) (n : Nat) (pos : 0 < n) (small : n+2 < 2^53)
    (valid : Ready (bmp (inputSource n small) flags node)) (budget : Nat) :
    (fallback (bmp (inputSource n small) flags node) budget none).map Subtype.val =
      some (output (n+1) (by omega)) := by
  have fits : n+1 < 2^53 := by omega
  have rep := represented h (separator_input n).1 valid.parsed
  have ps : points (inputSource n small) flags = 8232 :: List.replicate (n+1) 8233 := by
    rw [points,h.mode]
    change (separators n).map UTF16.single = _
    rw [separators,List.map_cons,List.map_cons,List.map_replicate,List.replicate_succ];rfl
  rw [ps] at rep
  obtain ⟨other,parsed,clean,eq⟩ := parse (n+1)
  apply (fallback_iff ..).mpr
  refine ⟨valid,runs (n+1),?_,Mixed.Compact.digits n pos fits,printable h _ fits,other,?_,?_,
    rep.counted.trans clean.count.symm,rep.names.trans (names clean).symm⟩
  · change table true node = _
    rw [table,rep.shape_eq];exact expanded_segments n
  · change success true (points (output (n+1) fits) flags) (flags.val.contains 117)
      (flags.val.contains 118) other
    rw [points,h.mode,h.noU,h.noV]
    change success true ((output (n+1) fits).val.map UTF16.single) false false other
    rw [points_eq];exact parsed
  · change table true other = _
    rw [table,eq];exact compact_segments _

theorem above (h : Flags flags) (n : Nat) (small : n+2 < 2^53) (large : 2^53 ≤ 6*(n+2))
    (valid : Ready (bmp (inputSource n small) flags node)) (budget : Nat) :
    let slots := bmp (inputSource n small) flags node
    let out := output (n+1) (by omega)
    (displayPattern slots budget).isSome = false ∧
      (displayOrCompact slots budget).map Subtype.val = some out ∧ out.val.length ≤ 30 := by
  intro slots out
  obtain ⟨ok,mixed⟩ := separator_input n
  have miss : (displayPattern slots budget).isSome = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    have size := (boundary h ok mixed valid budget).mp pass
    change ((separators n).flatMap emit).length < 2^53 at size
    rw [separator_expansion] at size;omega
  refine ⟨miss,?_,units_length _ (by omega)⟩
  rw [displayOrCompact,show displayPattern slots budget = none by simpa using miss]
  exact recovered h n (by omega) small valid budget

/-- All representable lengths and all valid BMP flags. The first pass,
priority, early errors, compiler and the fallback are checked separately. -/
theorem coverage (h : Flags flags) (n : Nat) (small : n+2 < 2^53) (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern true (inputSource n small) flags readBudget).val = some tree ∧
      Ready (bmp (inputSource n small) flags tree) ∧
      (displayOrCompact (bmp (inputSource n small) flags tree) displayBudget).isSome = true := by
  obtain ⟨ok,mixed⟩ := separator_input n
  obtain ⟨tree,read,valid⟩ := reader (src := inputSource n small) h ok readBudget
  refine ⟨tree,read,valid,?_⟩
  by_cases large : 2^53 ≤ 6*(n+2)
  · have pass := (above h n small large valid displayBudget).2.1
    exact Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [pass];rfl)
  · have size : ((separators n).flatMap emit).length < 2^53 := by rw [separator_expansion];omega
    have yes := displayOrCompact_of_display (chosen h ok valid.parsed mixed.ne size displayBudget)
    exact Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [yes];rfl)

end Compact

namespace Alternating
open Mixed.Alternating (pairs length runs admitted nonuniform escaped_length accumulated no_shortening)

/-- Adjacent runs do not help on alternating line and paragraph separators.
This is an exact limit of the current candidate policy, independent of
the parser budget or the Annex B BMP flags. -/
theorem answer (h : Flags flags) (n : Nat) (small : 2*n < 2^53) (readBudget displayBudget : Nat) :
    let src : JSString := ⟨pairs n,by rw [length];exact small⟩
    ∃ tree, (totalParsePattern true src flags readBudget).val = some tree ∧
      Ready (bmp src flags tree) ∧
      ((displayOrCompact (bmp src flags tree) displayBudget).isSome = true ↔
        12*n < 2^53) := by
  intro src
  have ok : Admits src.val := admitted n
  obtain ⟨tree,read,valid⟩ := reader h ok readBudget
  let slots := bmp src flags tree
  refine ⟨tree,read,valid,?_,fun fits => ?_⟩
  · intro hit
    by_cases fits : 12*n < 2^53
    · exact fits
    have mixed : Nonuniform src.val := nonuniform (n := n) (by omega)
    obtain ⟨_,old|⟨rs,s,eq,suggested,_⟩⟩ := (displayOrCompact_iff ..).mp hit
    · have size := (boundary h ok mixed valid displayBudget).mp
        ((displayPattern_iff slots _ _).mpr ⟨valid,old⟩)
      change ((pairs n).flatMap emit).length < 2^53 at size
      rw [escaped_length] at size
      exact size
    · have rep := (represented h ok valid.parsed).shape_eq
      rw [points,h.mode] at rep
      change shape true tree = some (sequence ((pairs n).map UTF16.single)) at rep
      change table true tree = some rs at eq
      rw [table,rep] at eq
      change collect _ [] = some rs at eq
      have same : runs n = rs := Option.some.inj ((accumulated n 0).symm.trans eq)
      subst rs
      change compact (runs n) = some s at suggested
      rw [no_shortening (Nat.le_of_not_lt fits)] at suggested
      contradiction
  · have size : (src.val.flatMap emit).length < 2^53 := by
      change ((pairs n).flatMap emit).length < 2^53
      rw [escaped_length];exact fits
    by_cases empty : src.val = []
    · have pass := (displayPattern_empty slots displayBudget (Subtype.ext empty)).mpr valid
      exact (displayOrCompact_iff ..).mpr ⟨valid,.inl ((displayPattern_iff ..).mp pass).2⟩
    · have pass := displayOrCompact_of_display (chosen h ok valid.parsed empty size displayBudget)
      exact Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [pass];rfl)

end Alternating
end Ecma262.RegExp.Reader.Respell.AnnexMixed
