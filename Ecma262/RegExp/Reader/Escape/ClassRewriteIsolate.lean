module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteEmit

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

open Respell.Mixed.Context

private theorem after_slash (main : (c.annexB && !c.unicodePattern) = false)
    (yes : (nt = .ClassEscape ∧ bindArgs c ρ args .UnicodeMode = true) ∨
      nt = .ClassSetReservedPunctuator)
    (d : Chart.D c ρ [.chars [92],.call nt args] (part ++ rest) rest) :
    NoBreak (spelling part) := by
  have span := List.append_cancel_right d.forest_span
  generalize part ++ rest = start at d
  cases d with
  | chars text next =>
    cases next with
    | @call _ rule _ _ _ _ _ _ mem on sub guard more =>
      cases more
      have allow : route (bindArgs c ρ args .UnicodeMode) .escaped rule.rhs = true := by
        rcases yes with ⟨rfl,mode⟩ | rfl
        · rw [main_rules main (by decide)] at mem
          change _ ∈ rulesClassEscape at mem
          simp only [rulesClassEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl|rfl|rfl <;> rw [mode] <;> rfl
        change _ ∈ rulesClassSetReservedPunctuator at mem
        simp only [rulesClassSetReservedPunctuator,List.mem_cons,List.not_mem_nil,or_false] at mem
        repeat' (first | (rcases mem with rfl | mem) | cases mem)
        all_goals rfl
      have h := protected_body main sub allow
      rw [List.append_cancel_right sub.forest_span] at h
      simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
      rw [←span,Leaf.sp,Notation.spelling_input,text]
      exact NoBreak.append.mpr ⟨by simp [NoBreak],noBreak_of_good h.1⟩

private theorem source (d : Chart.D c ρ [.call .SourceCharacter []] (part ++ rest) rest) :
    ∃ p, part = input [p] ∧ d.forest = [directNode p] := by
  have span := List.append_cancel_right d.forest_span
  generalize part ++ rest = start at d
  cases d with
  | call mem _ sub _ more =>
    cases more
    change _ ∈ rulesSourceCharacter at mem
    cases List.mem_singleton.mp mem
    obtain ⟨p,f⟩ := Inverse.source sub
    have matched := List.append_cancel_right sub.forest_span
    simp only [f,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at matched
    simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
    refine ⟨p,span.symm.trans matched.symm,?_⟩
    simp only [Derivation.forest,f,←matched];rfl

def Special (nt : NT) (ρ : Env) :=
  (nt = .ClassAtomNoDash ∧ ρ .UnicodeMode = true) ∨ nt = .ClassSetCharacter

private theorem classify_source (d : Chart.D c ρ [.call .SourceCharacter []] (part ++ rest) rest) :
    NoBreak (spelling part) ∨
      ∃ p : CodePoint, p.val ∈ [10,13,8232,8233] ∧ part = input [p] ∧ d.forest = [directNode p] := by
  obtain ⟨p,e,f⟩ := source d
  by_cases line : p.val ∈ [10,13,8232,8233]
  · exact .inr ⟨_,line,e,f⟩
  left;rw [e,Notation.spelling_input]
  simpa [NoBreak] using line

theorem isolate (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (tag : Special nt ρ)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest) :
    NoBreak (spelling part) ∨
      ∃ p : CodePoint, p.val ∈ [10,13,8232,8233] ∧ part = input [p] ∧ d.forest = [directNode p] := by
  rcases tag with ⟨rfl,mode⟩ | rfl
  · rw [main_rules main (by decide)] at mem
    change _ ∈ rulesClassAtomNoDash at mem
    rcases List.mem_cons.mp mem with rfl|last
    · exact classify_source d
    cases List.mem_singleton.mp last
    exact .inl (after_slash (ρ:=ρ) (args:=single) main (.inl ⟨rfl,mode⟩) d)
  change _ ∈ rulesClassSetCharacter at mem
  simp only [rulesClassSetCharacter,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · cases d with | look _ next => exact classify_source next
  · left; rw [← List.append_cancel_right d.forest_span]
    exact noBreak_of_good (protected_body main d (s := .outside) rfl).1
  · exact .inl (after_slash main (.inr rfl) d)
  · left; rw [← List.append_cancel_right d.forest_span]
    exact noBreak_of_good (protected_body main d (s := .outside) rfl).1

end Ecma262.RegExp.Reader.ClassRewrite
