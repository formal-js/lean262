module

public import Ecma262.RegExp.Reader.Escape.LeadingTerm

@[expose] public section

namespace Ecma262.RegExp.Reader.Leading.Inverse
open Grammar PatternGrammar Respell
open Respell.AnnexMixed (prod pass goal env grammar Represents)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {cs : List Node} {p : CodePoint} {rest : Grammar.Stream}

theorem trailingC (read : Hit [.call .Term pass] (input [99]) rest cs) :
    rest = [] ∧ ∃ node, cs = [node] ∧ Good node := by
  cases read.last rfl rfl
  obtain ⟨d,rfl⟩ := read
  obtain ⟨ts,ρ,children,tree⟩ := Mixed.Inverse.one d
  have safe : Mixed.Inverse.Safe (d.forest.flatMap Node.span) := by
    have e := d.forest_span
    rw [List.append_nil] at e
    rw [e,Mixed.Inverse.Safe,AnnexAudit.Priority.spelled]
    change ∀ p ∈ [99], Mixed.Simple p
    intro p mem
    cases List.mem_singleton.mp mem
    unfold Mixed.Simple;decide
  have raw := AnnexMixed.Inverse.every_child rfl d safe
  rw [tree] at raw ⊢
  obtain ⟨q,eq,meaning⟩ := raw _ (.head _)
  have span := d.forest_span
  rw [tree,eq] at span
  simp [Node.span,input] at span
  subst q
  exact ⟨rfl,_,rfl,_,meaning,fun _ => ⟨_,rfl⟩⟩

theorem alternative {p : CodePoint} {rest : Grammar.Stream} {cs : List Node} (small : p.val < 65536)
    (read : Hit [.call .Alternative pass] (input [92,p]) rest cs) :
    (rest = input [92,p] ∨ Ends p rest) ∧ ∃ node, cs = [node] ∧ Good node := by
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,_⟩ := read.call rfl
  change r ∈ rulesAlternative at mem
  rcases List.mem_cons.mp mem with rfl|last
  · obtain ⟨d,rfl⟩ := sub
    have same : rest = input [92,p] := by
      have span := d.forest_span
      rw [Mixed.Inverse.empty d] at span
      exact span
    rw [Mixed.Inverse.empty d]
    exact ⟨.inl same,_,rfl,.empty,⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩
  · cases List.mem_singleton.mp last
    obtain ⟨mid,_,right,before,after,rfl⟩ := sub.split
    have lt := shorter rfl rfl after.raw
    have le : mid.length ≤ 2 := by
      obtain ⟨d,_⟩ := before
      obtain ⟨_,eq⟩ := d.suffix
      have len := congrArg List.length eq
      rw [show (input [92,p]).length = 2 from rfl,List.length_append] at len
      omega
    obtain ⟨cut,_,rfl,x,rep,start⟩ := alternative small before
    have second : Ends p rest ∧ ∃ node, right = [node] ∧ Good node := by
      rcases cut with rfl|empty|⟨rfl,rfl⟩
      · exact term small after
      · rw [empty] at lt; exact (Nat.not_lt_zero _ lt).elim
      · exact (trailingC after).imp_left Or.inl
    obtain ⟨stop,_,rfl,y,meaning,endGood⟩ := second
    exact ⟨.inr stop,_,rfl,_,rep.next meaning env part,start.seq endGood⟩
termination_by 2 - rest.length
decreasing_by omega

theorem disjunction (small : p.val < 65536)
    (read : Hit [.call .Disjunction pass] (input [92,p]) [] cs) :
    ∃ node, cs = [node] ∧ Good node := by
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,_⟩ := read.call rfl
  change r ∈ rulesDisjunction at mem
  rcases List.mem_cons.mp mem with rfl|last
  · obtain ⟨_,_,rfl,_,rep,ok⟩ := alternative small sub
    exact ⟨_,rfl,_,rep.single _ _ _ (.inr rfl),ok⟩
  · cases List.mem_singleton.mp last
    obtain ⟨_,_,_,left,after,_⟩ := sub.split
    obtain ⟨_,_,_,bar,_,_⟩ := after.split
    have eq := (bar.symbol (ps := [124])).1
    rcases (alternative small left).1 with rfl|rfl|⟨rfl,rfl⟩ <;> simp [input] at eq

theorem pattern (small : p.val < 65536) (d : Parse grammar .Pattern goal (input [92,p])) :
    Good (root d) := by
  have head {ts} (d : Parse grammar .Pattern goal ts) : d.forest = [root d] := by
    cases d with
    | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
  have read : Hit [.call .Pattern goal] (input [92,p]) [] [root d] := ⟨d,head d⟩
  obtain ⟨r,mem,part,ns,e,_,sub,tree,_,_⟩ := read.call rfl
  change r ∈ rulesPattern at mem
  cases List.mem_singleton.mp mem
  obtain ⟨_,rfl,_,rep,ok⟩ := disjunction small sub
  rw [List.singleton_inj.mp tree]
  exact ⟨_,rep.single _ _ _ (.inl rfl),ok⟩

theorem successGood {tree : Node} (small : p.val < 65536)
    (ok : success true [92,p] false false tree) : Good tree := by
  obtain ⟨first,⟨count,d,_,rfl,e,_⟩,chosen⟩ := ok
  have noncapturing : countLeftCapturingParensWithin (root d) = 0 := by
    have cut := d.forest_span
    rw [List.append_nil] at cut
    have zero := Inverse.count d (by
      rw [cut,AnnexAudit.Priority.spelled]
      change 40 ∉ [92,p.val] ∨ 41 ∉ [92,p.val]
      simp;omega)
    have head {ts c args} (d : Parse c .Pattern args ts) : d.forest = [root d] := by
      cases d with
      | call _ _ _ _ next => cases next; simp [Derivation.forest,root]
    rw [head d,List.map_singleton,List.sum_singleton] at zero
    exact zero
  cases e.trans noncapturing
  obtain ⟨s,meaning,compiled⟩ := pattern small d
  rw [meaning.unnamed,ite_eq_right (by decide)] at chosen
  subst tree
  exact ⟨s,meaning,compiled⟩

end Ecma262.RegExp.Reader.Leading.Inverse
