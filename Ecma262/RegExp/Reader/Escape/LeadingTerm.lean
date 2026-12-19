module

public import Ecma262.RegExp.Reader.Escape.LeadingValue

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leading.Inverse
open Grammar PatternGrammar Respell
open Respell.AnnexMixed
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {cs : List Node} {p : CodePoint} {part rest : Grammar.Stream}

def Ends (p : CodePoint) (rest : Grammar.Stream) := rest = [] ∨ (p = 99 ∧ rest = input [99])

private theorem afterSlash {nt : NT} {r : Rule} (rule : r ∈ productions grammar nt)
    (read : matchesRule grammar (productions grammar) env (input [92,p]) r) :
    r ∈ (productions grammar nt).filter (fun r => !(Bound.absent [92] r)) := by
  apply List.mem_filter.mpr
  refine ⟨rule,?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact fun bad => Bound.exclude (ps := [92]) (tail := input [p]) bad read

theorem assertion (eq : input [92,p] = part ++ rest)
    (read : Hit [.call .Assertion assertArgs] (input [92,p]) rest cs) :
    Ends p rest ∧ Good (.production .Term part env cs) := by
  obtain ⟨r,mem,x,ns,e,matched,sub,rfl,_,_⟩ := read.call rfl
  have h := List.append_cancel_right (eq.symm.trans e)
  subst part
  have possible := afterSlash mem matched
  change r ∈ [rulesAssertion_B[2],rulesAssertion_B[3]] at possible
  rcases List.mem_cons.mp possible with rfl|later
  · obtain ⟨split,rfl⟩ := sub.symbol (ps := [92,98])
    simp [input] at split
    obtain ⟨rfl,rfl⟩ := split
    rw [List.append_nil] at e
    subst x
    exact ⟨.inl rfl,.anchor [92,98],⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩
  · cases List.mem_singleton.mp later
    obtain ⟨split,rfl⟩ := sub.symbol (ps := [92,66])
    simp [input] at split
    obtain ⟨rfl,rfl⟩ := split
    rw [List.append_nil] at e
    subst x
    exact ⟨.inl rfl,.anchor [92,66],⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩

theorem extended (small : p.val < 65536) (eq : input [92,p] = part ++ rest)
    (read : Hit [.call .ExtendedAtom named] (input [92,p]) rest cs) :
    Ends p rest ∧ Good (.production .Term part env cs) := by
  obtain ⟨r,mem,x,ns,e,matched,sub,rfl,_,_⟩ := read.call rfl
  have h := List.append_cancel_right (eq.symm.trans e)
  subst part
  have possible := afterSlash mem matched
  change r ∈ [rulesExtendedAtom[1],rulesExtendedAtom[2],rulesExtendedAtom[8]] at possible
  simp only [List.mem_cons,List.not_mem_nil,or_false] at possible
  rcases possible with rfl|rfl|rfl
  · obtain ⟨_,_,_,slash,atom,rfl⟩ := sub.split
    obtain ⟨_,rfl⟩ := slash.symbol (ps := [92])
    cases Bound.one 92 (ts := input [p]) slash.raw
    cases atom.last (p := p) rfl rfl
    rw [List.append_nil] at e
    subst x
    exact ⟨.inl rfl,atomValue small atom⟩
  · obtain ⟨_,_,_,slash,look,rfl⟩ := sub.split
    obtain ⟨_,rfl⟩ := slash.symbol (ps := [92])
    cases Bound.one 92 (ts := input [p]) slash.raw
    obtain ⟨rfl,rfl,check⟩ := look.look
    have same : p = 99 := by
      apply Fin.ext
      change p.val = 99
      simpa [ahead,input,Grammar.spelling] using check
    subst p
    have partEq : x = input [92] := List.append_cancel_right (bs := input [99]) e.symm
    subst x
    exact ⟨.inr ⟨rfl,rfl⟩,.token [92],⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩
  · obtain ⟨r,m,y,_,eq,_,char,_,cond,_⟩ := sub.call rfl
    change r ∈ rulesExtendedPatternCharacter at m
    cases List.mem_singleton.mp m
    cases Bound.source (p := 92) (ts := input [p]) char.raw
    have partEq : y = input [92] := List.append_cancel_right (bs := input [p]) eq.symm
    subst y
    contradiction

theorem term (small : p.val < 65536)
    (read : Hit [.call .Term pass] (input [92,p]) rest cs) :
    Ends p rest ∧ ∃ node, cs = [node] ∧ Good node := by
  obtain ⟨r,mem,part,ns,e,matched,sub,rfl,_,_⟩ := read.call rfl
  have possible := afterSlash mem matched
  change r ∈ [rulesTerm_B[4],rulesTerm_B[5],rulesTerm_B[6]] at possible
  simp only [List.mem_cons,List.not_mem_nil,or_false] at possible
  rcases possible with rfl|rfl|rfl
  · exact (assertion e sub).imp_right (fun h => ⟨_,rfl,h⟩)
  · exact (noQuantifier p matched).elim
  · exact (extended small e sub).imp_right (fun h => ⟨_,rfl,h⟩)

end Ecma262.RegExp.Reader.Leading.Inverse
