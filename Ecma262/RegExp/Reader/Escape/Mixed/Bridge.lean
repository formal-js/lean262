module

public import Ecma262.RegExp.Reader.Escape.Mixed.Compact
public import Ecma262.RegExp.Reader.Escape.Mixed.Fallback

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Compact
open Grammar Segments
set_option maxRecDepth 4096

def runs (n : Nat) : List Run := [⟨8232,1⟩,⟨8233,n⟩]

theorem expanded_tail (n m : Nat) :
    collect (expanded n) [⟨8233,m⟩] = some (runs (n+m)) := by
  induction n generalizing m with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [expanded_succ]
    change collect (expanded n) [⟨8233,1+m⟩] = _
    rw [ih,show n + (1 + m) = n + 1 + m by omega]

theorem expanded_segments (n : Nat) :
    collect (expanded (n+1)) [] = some (runs (n+1)) := by
  rw [expanded_succ]
  exact expanded_tail n 1

theorem compact_segments (n : Nat) :
    collect (compactShape n) [] = some (runs n) := by
  simp only [compactShape,collect,ite_true]
  rfl

theorem digits (n : Nat) (pos : 0 < n) (small : n+1 < 2^53) :
    compact (runs (n+1)) = some (output (n+1) small) := by
  have first : write ⟨8232,1⟩ = some [92,117,50,48,50,56] := rfl
  have second : write ⟨8233,n+1⟩ =
      some ([92,117,50,48,50,57] ++ digitsPart (n+1)) := by
    simp only [write,ite_eq_right (show n+1 ≠ 1 by omega)]
    rfl
  have emit : (runs (n+1)).mapM write = some
      [[92,117,50,48,50,56],[92,117,50,48,50,57] ++ digitsPart (n+1)] := by
    rw [runs,List.mapM_cons,first,List.mapM_cons,second];rfl
  rw [compact,emit]
  simp only [runs,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,bind,Option.bind,
    List.flatten_cons,List.flatten_nil,List.append_nil]
  change fromUnits (units (n+1)) = _
  rw [fromUnits,dite_eq_left (show (units (n+1)).length < 2^53 from (output (n+1) small).property)];rfl

theorem recovered (n : Nat) (pos : 0 < n) (h : n+2 < 2^53) {tree : Node}
    (ok : Ready (slot n h tree)) (budget : Nat) :
    (fallback (slot n h tree) budget none).map Subtype.val =
      some (output (n+1) (by omega)) := by
  have small : n+1 < 2^53 := by omega
  obtain ⟨orig,good⟩ := input_shape n h ok
  obtain ⟨other,parsed,clean,eq⟩ := parse (n+1)
  apply (fallback_iff ..).mpr
  refine ⟨ok,runs (n+1),?_,digits n pos small,printable _ small,other,?_,?_,
    good.counted.trans clean.counted.symm,(names good).trans (names clean).symm⟩
  · change table false tree = _
    rw [table,orig]; exact expanded_segments n
  · change PatternGrammar.success false ((output (n+1) small).val.map UTF16.single) false false other
    rw [points_eq];exact parsed
  · change table false other = _
    rw [table,eq]; exact compact_segments _

/-- Every string in the mixed separator family now has a display at
all budgets, including those longer than the pointwise ceiling. -/
theorem coverage (n : Nat) (h : n+2 < 2^53) (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern false (source n h) JSString.empty readBudget).val = some tree ∧
      (displayOrCompact (slot n h tree) displayBudget).isSome = true := by
  obtain ⟨ok,mixed⟩ := separator_input n
  obtain ⟨tree,read,valid,test⟩ := read_display (s := source n h) contextFlags ok mixed readBudget displayBudget
  refine ⟨tree,read,?_⟩
  rw [displayOrCompact]
  split
  · rfl
  · rename_i fail
    have pos : 0 < n := by
      have tooBig : ¬ ((separators n).flatMap emit).length < 2^53 := by
        intro size
        have success := test.mpr size
        change (displayPattern (slot n h tree) displayBudget).isSome = true at success
        rw [fail] at success
        contradiction
      rw [separator_expansion] at tooBig
      omega
    have pass := recovered n pos h valid displayBudget
    exact Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [pass];rfl)

/-- In particular the previously sharp failure is now answered by the
compact form itself. Its length is bounded independently of the input. -/
theorem sharp_answer (readBudget displayBudget : Nat) :
    ∃ slots out, slots.source.val.length = (2^53 + 5) / 6 ∧
      (totalParsePattern false slots.source JSString.empty readBudget).val = some slots.pattern ∧
      Ready slots ∧ (displayPattern slots displayBudget).isSome = false ∧
      (displayOrCompact slots displayBudget).map Subtype.val = some out ∧ out.val.length ≤ 30 := by
  suffices witness : ∀ n, n + 2 = (2^53 + 5) / 6 →
      ∃ slots out, slots.source.val.length = (2^53 + 5) / 6 ∧
        (totalParsePattern false slots.source JSString.empty readBudget).val = some slots.pattern ∧
        Ready slots ∧ (displayPattern slots displayBudget).isSome = false ∧
        (displayOrCompact slots displayBudget).map Subtype.val = some out ∧ out.val.length ≤ 30 from
    witness ((2^53 + 5) / 6 - 2) (by decide)
  intro n eq
  have h : n+2 < 2^53 := by omega
  obtain ⟨ok,mixed⟩ := separator_input n
  obtain ⟨tree,read,valid,test⟩ := read_display (s := source n h) contextFlags ok mixed readBudget displayBudget
  have miss : (displayPattern (slot n h tree) displayBudget).isSome = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have size := test.mp yes
    change ((separators n).flatMap emit).length < 2^53 at size
    rw [separator_expansion] at size
    omega
  refine ⟨slot n h tree,output (n+1) (by omega),(separator_length n).trans eq,read,valid,
    miss,?_,units_length _ (by omega)⟩
  rw [displayOrCompact,show displayPattern (slot n h tree) displayBudget = none by simpa using miss]
  exact recovered n (by omega) h valid displayBudget

end Ecma262.RegExp.Reader.Respell.Mixed.Compact
