module

public import Ecma262.RegExp.Reader.Escape.Periodic.Source
public import Ecma262.RegExp.Reader.Escape.ClassRewritePeriod

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar Respell Respell.Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

open Respell.Mixed.Alternating Respell.Mixed.Segments Respell.AnnexMixed.AllModes

namespace Boundary

def points (n : Nat) := pairs n ++ [8232,8232]

theorem units (n : Nat) : (points n).length = 2*n+2 := by
  rw [points,List.length_append,Alternating.length];rfl

def original (n : Nat) (fits : 2*n+2 < 2^53) : JSString := ⟨points n, by rw [units];exact fits⟩

theorem allowed (n : Nat) : Admits (points n) := by
  rw [points,Admits,List.forall_mem_append]
  refine ⟨admitted _,?_⟩
  intro u mem;simp at mem;subst u;unfold Simple;decide

theorem mixed (pos : 0 < n) : Nonuniform (points n) := by
  obtain ⟨u,m,h⟩ := nonuniform pos
  refine ⟨u,List.mem_append_left _ m,?_⟩
  unfold points
  generalize pairs n = ps at *
  cases ps <;> first | contradiction | exact h

theorem escaped (n : Nat) : ((points n).flatMap emit).length = 12*n+12 := by
  rw [points,List.flatMap_append,List.length_append,escaped_length];rfl

theorem original_points (n : Nat) (fits : 2*n+2 < 2^53) (flags : JSString) :
    Mixed.points (original n fits) flags = (pairs n).map UTF16.single ++ [8232,8232] := by
  have low : ∀ u ∈ points n, u.val < 55296 := by
    rw [points,List.forall_mem_append]
    exact ⟨Periodic.low n, by intro u mem;simp at mem;subst u;decide⟩
  have append : (points n).map UTF16.single = (pairs n).map UTF16.single ++ [8232,8232] :=
    List.map_append
  unfold Mixed.points text
  split
  · exact (Periodic.scan_low _ low).trans append
  exact append

def pieces (n : Nat) := runs n ++ [⟨8232,2⟩]

private theorem accumulated (n m : Nat) :
    collect (sequence ((pairs n).map UTF16.single)) (pieces m) = some (pieces (n+m)) := by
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

theorem as_runs (n : Nat) :
    collect (sequence ((pairs n).map UTF16.single ++ [8232,8232])) [] = some (pieces n) := by
  have eq (ps : Source) : ps ++ [8232,8232] = (ps ++ [8232]) ++ [8232] := by simp
  rw [eq,sequence_snoc,sequence_snoc]
  exact accumulated n 0

theorem as_word (n : Nat) :
    Periodic.collect (sequence ((pairs n).map UTF16.single ++ [8232,8232])) [] = some (word n) := by
  have eq (ps : Source) : ps ++ [8232,8232] = (ps ++ [8232]) ++ [8232] := by simp
  rw [eq,sequence_snoc,sequence_snoc]
  exact Periodic.source_word n [8232,8232]

theorem no_runs (large : 2^53 ≤ 12*n+9) : compact (pieces n) = none := by
  let extra : Units := [92,117,50,48,50,56,123,50,125]
  have printed : (pieces n).mapM write = some (chunks n ++ [extra]) := by
    have one : Segments.write ⟨8232,2⟩ = some extra := by
      change some (([92,117,50,48,50,56] : Units) ++ ([123] ++ digits decimal 2 ++ [125])) = _
      rw [digits]; rfl
    rw [pieces,List.mapM_append,writes,List.mapM_cons,one];rfl
  have ne : (pieces n).isEmpty = false := by simp [pieces]
  have big : ¬ (chunks n ++ [extra]).flatten.length < 2^53 := by
    rw [List.flatten_append,List.length_append,width]
    exact Nat.not_lt.mpr large
  rw [compact,printed,ne]
  change fromUnits (chunks n ++ [extra]).flatten = none
  rw [fromUnits,dite_eq_right big]

end Boundary

end Ecma262.RegExp.Reader.ClassRewrite
