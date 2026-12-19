module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteDomain

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

open Respell.Periodic

namespace Boundary

private theorem alternates (n : Nat) (a b : List Nat) :
    copies [8232,8233] n ≠ a ++ 8232 :: 8232 :: b := by
  induction n generalizing a with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies_succ]
    rcases a with _|⟨u,_|⟨v,a⟩⟩
    · simp
    · simp
    · simpa using fun (h : 8232 = u ∧ 8233 = v ∧ copies [8232,8233] n = a ++ 8232 :: 8232 :: b) =>
        ih a h.2.2

private theorem ends {block init tail : List Nat} (wide : 2 ≤ block.length)
    (eq : init ++ block = tail ++ [8232,8232]) :
    ∃ start, block = start ++ [8232,8232] := by
  have rev := congrArg List.reverse eq
  rw [List.reverse_append,List.reverse_append] at rev
  have len : block.reverse.length = block.length := List.length_reverse
  generalize h : block.reverse = ys at rev len
  rcases ys with _|⟨a,_|⟨b,ys⟩⟩
  · simp at len;omega
  · simp at len;omega
  · simp at rev
    obtain ⟨rfl,rfl,_⟩ := rev
    refine ⟨ys.reverse,?_⟩
    simpa using congrArg List.reverse h

def word (n : Nat) := copies [8232,8233] n ++ [8232,8232]

theorem aperiodic (pos : 0 < n) : period (word n) = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro w read
  obtain ⟨block,m,rfl,non,many,eq⟩ := (period_iff.mp read).1
  have bound : block.length ≤ (copies [8232,8233] n).length := by
    have len := congrArg List.length eq
    rw [word,List.length_append,copies_length,copies_length] at len
    have twice := Nat.mul_le_mul_right block.length many
    rw [copies_length]
    simp only [List.length_cons,List.length_nil] at len ⊢
    omega
  have head : ∃ tail, copies [8232,8233] n = block ++ tail := by
    have pre := first_copy (xs := block) (show 0 < m by omega)
    rw [←eq,word,List.take_append_of_le_length bound] at pre
    exact ⟨_,(List.take_append_drop block.length _).symm.trans (by rw [pre])⟩
  obtain ⟨start,pre⟩ := head
  have wide : 2 ≤ block.length := by
    apply Classical.byContradiction;intro small
    rcases block with _|⟨a,_|⟨b,tail⟩⟩
    · contradiction
    · rcases m with _|_|m <;> try omega
      rcases n with _|n
      · contradiction
      rw [word,copies_succ,copies_succ [a],copies_succ [a]] at eq
      simp at eq
      omega
    · simp at small
  cases m with
  | zero => contradiction
  | succ m =>
    rw [copies_snoc] at eq
    obtain ⟨xs,h⟩ := ends wide eq.symm
    rw [h,List.append_assoc] at pre
    exact alternates _ xs start pre

end Boundary

end Ecma262.RegExp.Reader.ClassRewrite
