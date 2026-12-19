module

public import Ecma262.RegExp.Reader.Escape.TrailingPrefix

@[expose] public section

namespace Ecma262.RegExp.Reader.Trailing
open Grammar PatternGrammar Respell
open Respell.AnnexMixed (prod pass goal env grammar Represents)
open Leading.Inverse (Hit Ends Good)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {p q : CodePoint} {xs : Source} {cs : List Node} {tail rest ts : Grammar.Stream}

theorem plainStep (h : Plain p) (next : q.val ∉ [42,43,63,123])
    (read : Hit [.call .Term pass] (input [p] ++ (input [q] ++ tail)) rest cs) :
    rest = input [q] ++ tail ∧ ∃ node, cs = [node] ∧ Good node := by
  obtain ⟨r,rule,part,ns,span,matched,sub,eq,_,_⟩ := read.call rfl
  change r ∈ rulesTerm_B.take 5 ++ [rulesTerm_B[5],rulesTerm_B[6]] at rule
  rcases List.mem_append.mp rule with early|last
  · exact (AnnexMixed.Bound.exclude (ps := [p]) (List.all_eq_true.mp (earlierTerm h) r early) matched).elim
  rcases List.mem_cons.mp last with rfl|last
  · exact (noQuantifier h next matched).elim
  cases List.mem_singleton.mp last
  cases atomWidth h sub.raw
  cases List.append_cancel_right span
  obtain ⟨d,rfl⟩ := read
  have safe : Mixed.Inverse.Safe (d.forest.flatMap Node.span) := by
    rw [List.append_cancel_right d.forest_span,Mixed.Inverse.Safe,AnnexAudit.Priority.spelled]
    change ∀ n ∈ [p.val], Mixed.Simple n
    exact fun n m => (List.mem_singleton.mp m).symm ▸ h.simple
  have raw := AnnexMixed.Inverse.every_child rfl d safe
  rw [eq] at raw ⊢
  obtain ⟨y,same,meaning⟩ := raw _ (.head _)
  have e : p = y := List.singleton_inj.mp (Notation.input_inj same)
  subst y
  have lit : Mixed.operand p = .literal (some p.val) := by
    simp [Plain,SyntaxCharacter] at h
    simp [Mixed.operand,h]
  rw [lit] at meaning
  refine ⟨rfl,_,rfl,_,meaning,?_⟩
  intro record
  change ∃ f, characterMatcher (d := .forward) record p.val = some f
  simp [characterMatcher,h.2]

/-- A suffix at a term boundary either still has an ordinary prefix,
starts at the escape, is the c left by Annex B, or is empty. -/
def Boundary (p : CodePoint) (rest : Grammar.Stream) :=
  (∃ ys, PlainText ys ∧ rest = input (ys ++ [92,p])) ∨ Ends p rest

theorem Boundary.next (small : p.val < 65536) (stop : Boundary p ts)
    (read : Hit [.call .Term pass] ts rest cs) :
    Boundary p rest ∧ ∃ node, cs = [node] ∧ Good node := by
  rcases stop with ⟨ys,safe,rfl⟩|rfl|⟨rfl,rfl⟩
  · cases ys with
    | nil => exact (Leading.Inverse.term small read).imp_left Or.inr
    | cons y ys =>
      have more : PlainText ys := fun z m => safe z (.tail _ m)
      have step : rest = input (ys ++ [92,p]) ∧ ∃ node, cs = [node] ∧ Good node := by
        cases ys with
        | nil => exact plainStep (q := 92) (tail := input [p]) (safe y (.head _)) (by decide) read
        | cons z zs =>
          exact plainStep (q := z) (tail := input (zs ++ [92,p]))
            (safe y (.head _)) (more z (.head _)).noQuant read
      exact ⟨.inl ⟨ys,more,step.1⟩,step.2⟩
  · exact (Nat.not_lt_zero _ (Leading.shorter rfl rfl read.raw)).elim
  · exact (Leading.Inverse.trailingC read).imp_left (fun h => .inr (.inl h))

theorem Boundary.noBar (stop : Boundary p ts) : ts ≠ input [124] ++ tail := by
  intro same
  rcases stop with ⟨ys,ok,rfl⟩|rfl|⟨rfl,rfl⟩
  · cases ys with
    | nil => simp [input] at same
    | cons x xs =>
      have e : x = 124 := by simp [input] at same; exact same.1
      subst x
      exact (ok 124 (.head _)).1 (by decide)
  · contradiction
  · simp [input] at same

theorem alternative {rest : Grammar.Stream} {cs : List Node}
    (ok : PlainText xs) (small : p.val < 65536)
    (read : Hit [.call .Alternative pass] (input (xs ++ [92,p])) rest cs) :
    Boundary p rest ∧ ∃ node, cs = [node] ∧ Good node := by
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,_⟩ := read.call rfl
  change r ∈ rulesAlternative at mem
  rcases List.mem_cons.mp mem with rfl|last
  · obtain ⟨d,rfl⟩ := sub
    have same : rest = input (xs ++ [92,p]) := by
      have span := d.forest_span
      rw [Mixed.Inverse.empty d] at span
      exact span
    rw [Mixed.Inverse.empty d]
    exact ⟨.inl ⟨_,ok,same⟩,_,rfl,.empty,⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩
  · cases List.mem_singleton.mp last
    obtain ⟨mid,_,_,before,after,rfl⟩ := sub.split
    have lt := Leading.shorter rfl rfl after.raw
    have le : mid.length ≤ (input (xs ++ [92,p])).length := by
      obtain ⟨d,_⟩ := before
      obtain ⟨_,eq⟩ := d.suffix
      rw [eq,List.length_append];omega
    obtain ⟨cut,_,rfl,_,rep,start⟩ := alternative ok small before
    obtain ⟨stop,_,rfl,_,meaning,endGood⟩ := cut.next small after
    exact ⟨stop,_,rfl,_,rep.next meaning env part,start.seq endGood⟩
termination_by (input (xs ++ [92,p])).length - rest.length
decreasing_by omega

theorem pattern (ok : PlainText xs) (small : p.val < 65536)
    (d : Parse grammar .Pattern goal (input (xs ++ [92,p]))) : Good (root d) := by
  have head {ts} (d : Parse grammar .Pattern goal ts) : d.forest = [root d] := by
    cases d with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  have read : Hit [.call .Pattern goal] (input (xs ++ [92,p])) [] [root d] := ⟨d,head d⟩
  obtain ⟨r,mem,part,ns,_,_,sub,tree,_,_⟩ := read.call rfl
  change r ∈ rulesPattern at mem
  cases List.mem_singleton.mp mem
  rw [List.singleton_inj.mp tree]
  obtain ⟨r,mem,part,ns,_,_,sub,rfl,_,_⟩ := sub.call rfl
  change r ∈ rulesDisjunction at mem
  rcases List.mem_cons.mp mem with rfl|last
  · obtain ⟨_,_,rfl,_,rep,good⟩ := alternative ok small sub
    exact ⟨_,(rep.single _ _ _ (.inr rfl)).single _ _ _ (.inl rfl),good⟩
  · cases List.mem_singleton.mp last
    obtain ⟨_,_,_,left,after,_⟩ := sub.split
    obtain ⟨_,_,_,bar,_,_⟩ := after.split
    exact ((alternative ok small left).1.noBar (bar.symbol (ps := [124])).1).elim

theorem successGood {tree : Node} (safe : PlainText xs) (small : p.val < 65536)
    (ok : success true (xs ++ [92,p]) false false tree) : Good tree := by
  obtain ⟨first,⟨count,d,_,rfl,e,_⟩,chosen⟩ := ok
  have noncapturing : countLeftCapturingParensWithin (root d) = 0 := by
    have cut := d.forest_span
    rw [List.append_nil] at cut
    have zero := Leading.Inverse.count d (by
      rw [cut,AnnexAudit.Priority.spelled,List.map_append]
      have no : 40 ∉ xs.map Fin.val ∧ 41 ∉ xs.map Fin.val := by
        constructor <;> intro mem <;> obtain ⟨v,m,h⟩ := List.mem_map.mp mem
        all_goals
          have simple := (safe v m).simple
          simp [Mixed.Simple,h] at simple
      simp [no];omega)
    have head {ts c args} (d : Parse c .Pattern args ts) : d.forest = [root d] := by
      cases d with
      | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
    rw [head d,List.map_singleton,List.sum_singleton] at zero
    exact zero
  cases e.trans noncapturing
  obtain ⟨s,meaning,compiled⟩ := pattern safe small d
  rw [meaning.unnamed,ite_eq_right (by decide)] at chosen
  subst tree
  exact ⟨s,meaning,compiled⟩

end Ecma262.RegExp.Reader.Trailing
