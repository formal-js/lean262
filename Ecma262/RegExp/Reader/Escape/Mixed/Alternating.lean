module

public import Ecma262.RegExp.Reader.Escape.Mixed.Fallback
public import Ecma262.RegExp.Reader.Escape.Mixed

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Alternating
open Grammar Segments
set_option maxRecDepth 4096

def pairs : Nat → Units
  | 0 => []
  | n+1 => pairs n ++ [8232,8233]

theorem length (n : Nat) : (pairs n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairs,List.length_append,ih];simp;omega

theorem escaped_length (n : Nat) : ((pairs n).flatMap emit).length = 12*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,List.flatMap_append,List.length_append,ih,
      show (([8232,8233] : Units).flatMap emit).length = 12 from rfl]
    omega

theorem admitted (n : Nat) : Admits (pairs n) := by
  induction n with
  | zero => simp [Admits,pairs]
  | succ n ih =>
    rw [Admits,pairs,List.forall_mem_append]
    refine ⟨ih,?_⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl|tail
    · unfold Simple; decide
    · obtain rfl := List.mem_singleton.mp tail; unfold Simple; decide

theorem nonuniform {n : Nat} (pos : 0 < n) : Nonuniform (pairs n) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have left : (8232 : Unit16) ∈ pairs (n+1) := List.mem_append_right _ (.head _)
    have right : (8233 : Unit16) ∈ pairs (n+1) := List.mem_append_right _ (.tail _ (.head _))
    by_cases eq : (8232 : Unit16) = (pairs (n+1)).headD 0
    · exact ⟨8233,right,fun e => (show (8233 : Unit16) ≠ 8232 by decide) (e.trans eq.symm)⟩
    · exact ⟨8232,left,eq⟩

def runs : Nat → List Run
  | 0 => []
  | n+1 => ⟨8232,1⟩ :: ⟨8233,1⟩ :: runs n

theorem accumulated (n m : Nat) :
    collect (sequence ((pairs n).map UTF16.single)) (runs m) = some (runs (n+m)) := by
  induction n generalizing m with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [pairs,List.map_append]
    have eq : ∀ ps : Source, sequence (ps ++ [8232,8233]) =
        .sequence (.sequence (sequence ps) (.literal (some 8232))) (.literal (some 8233)) := by
      intro ps
      rw [show ps ++ [8232,8233] = (ps ++ [8232]) ++ [8233] by simp,sequence_snoc,sequence_snoc]
      rfl
    change collect (sequence ((pairs n).map UTF16.single ++ [8232,8233])) _ = _
    rw [eq,show n + 1 + m = n + (m + 1) by omega,← ih]
    cases m <;> rfl

def chunks : Nat → List Units
  | 0 => []
  | n+1 => [92,117,50,48,50,56] :: [92,117,50,48,50,57] :: chunks n

theorem writes (n : Nat) : (runs n).mapM write = some (chunks n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runs,List.mapM_cons,List.mapM_cons,ih];rfl

theorem width (n : Nat) : (chunks n).flatten.length = 12*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chunks,List.flatten_cons,List.length_append,ih,List.length_cons,List.length_nil]
    omega

theorem no_shortening {n : Nat} (tooLong : 2^53 ≤ 12*n) : compact (runs n) = none := by
  have pos : 0 < n := by omega
  have ne : (runs n).isEmpty = false := by cases n <;> first | contradiction | rfl
  have big : ¬ (chunks n).flatten.length < 2^53 := by rw [width];omega
  rw [compact,writes,ne]
  change fromUnits (chunks n).flatten = none
  rw [fromUnits,dite_eq_right big]

theorem answer (n : Nat) (h : 2*n < 2^53) (readBudget displayBudget : Nat) :
    let src : JSString := ⟨pairs n,by rw [length];exact h⟩
    ∃ tree, (totalParsePattern false src JSString.empty readBudget).val = some tree ∧
      Ready ⟨src,JSString.empty,tree,false⟩ ∧
      ((displayOrCompact ⟨src,JSString.empty,tree,false⟩ displayBudget).isSome = true ↔
        12*n < 2^53) := by
  intro src
  have flags : Flags false JSString.empty := ⟨rfl,by decide,rfl⟩
  have ok : Admits src.val := admitted n
  obtain ⟨tree,read,valid⟩ := reader flags ok readBudget
  let slots := Slots.mk src JSString.empty tree false
  refine ⟨tree,read,valid,?_,fun small => ?_⟩
  · intro hit
    by_cases small : 12*n < 2^53
    · exact small
    have mixed : Nonuniform src.val := nonuniform (n := n) (by omega)
    obtain ⟨_,old|⟨rs,s,eq,suggested,_⟩⟩ := (displayOrCompact_iff ..).mp hit
    · have size := ((boundary flags ok mixed displayBudget).mp
        ((displayPattern_iff slots _ _).mpr ⟨valid,old⟩)).2
      change ((pairs n).flatMap emit).length < 2^53 at size
      rw [escaped_length] at size
      exact size
    · have rep := (represented flags ok valid.parsed).shape_eq
      change shape false tree = some (sequence ((pairs n).map UTF16.single)) at rep
      change table false tree = some rs at eq
      rw [table,rep] at eq
      change collect _ [] = some rs at eq
      have same : runs n = rs := Option.some.inj ((accumulated n 0).symm.trans eq)
      subst rs
      change compact (runs n) = some s at suggested
      rw [no_shortening (Nat.le_of_not_lt small)] at suggested
      contradiction
  · have size : (src.val.flatMap emit).length < 2^53 := by
      change ((pairs n).flatMap emit).length < 2^53
      rw [escaped_length];exact small
    have old := (cover flags ok size displayBudget).mpr valid.parsed
    exact (displayOrCompact_iff ..).mpr ⟨valid,.inl ((displayPattern_iff ..).mp old).2⟩

end Ecma262.RegExp.Reader.Respell.Mixed.Alternating
