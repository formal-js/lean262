module

public import Ecma262.RegExp.Reader.Escape.LeadingInverse

@[expose] public section

namespace Ecma262.RegExp.Reader.Leading.Inverse
open Grammar PatternGrammar Respell
open Respell.AnnexMixed
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {cs : List Node} {p : CodePoint} {r : Rule}

def Good (tree : Node) := ∃ s, Represents tree s ∧ Compiles s
def EscapeGood (p : CodePoint) (cs : List Node) := Good
  (ordinary [92,p] [.terminal (input [92]),prod .AtomEscape [p] cs])

theorem identity (small : p.val < 65536)
    (read : Hit [.call .IdentityEscape charArgs] (input [p]) [] cs) :
    EscapeGood p [prod .CharacterEscape [p] cs] := by
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,on⟩ := read.call rfl
  rw [List.append_nil] at e; subst part
  change r ∈ rulesIdentityEscape_B at mem
  simp only [rulesIdentityEscape_B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact Bool.noConfusion (on _ _ (.head _))
  · exact Bool.noConfusion (on _ _ (.head _))
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,on⟩ := sub.call rfl
  rw [List.append_nil] at e; subst part
  change r ∈ rulesSourceCharacterIdentityEscape at mem
  rcases List.mem_cons.mp mem with rfl|mem
  case inr => cases List.mem_singleton.mp mem;exact Bool.noConfusion (on _ _ (.head _))
  obtain ⟨r,mem,part,ns,e,_,⟨d,rfl⟩,rfl,_,_⟩ := sub.call rfl
  rw [List.append_nil] at e; subst part
  change r ∈ rulesSourceCharacter at mem
  cases List.mem_singleton.mp mem
  obtain ⟨q,eq⟩ := Mixed.Inverse.source d
  have same := d.forest_span
  rw [eq] at same ⊢
  simp [Node.span,input] at same
  subst q
  refine ⟨.literal (some p.val),⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
  intro record
  change ∃ f, characterMatcher (d := .forward) record p.val = some f
  simp [characterMatcher,small]

theorem octalDigit (h : Hit [.call .NonZeroOctalDigit []] (input [p]) [] cs) :
    p.val ∈ [49,50,51,52,53,54,55] ∧ cs = [prod .NonZeroOctalDigit [p] [prod .OctalDigit [p] [.terminal (input [p])]]] := by
  obtain ⟨r,mem,_,_,_,_,sub,rfl,guard,_⟩ := h.call rfl
  change r ∈ rulesNonZeroOctalDigit at mem
  cases List.mem_singleton.mp mem
  simp only [List.append_nil] at *
  subst_vars
  change (![[48]].contains [p.val]) = true at guard
  have ne : p.val ≠ 48 := by simpa using guard
  obtain ⟨r,mem,part,ns,eq,_,digit,rfl,_,_⟩ := sub.call rfl
  rw [List.append_nil] at eq;subst part
  change r ∈ rulesOctalDigit at mem
  simp only [rulesOctalDigit,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    obtain ⟨v,rfl⟩ := digit.char
    simp [v,prod] at ne ⊢

theorem legacy (h : Hit [.call .LegacyOctalEscapeSequence []] (input [p]) [] cs) :
    EscapeGood p [prod .CharacterEscape [p] cs] := by
  obtain ⟨r,mem,part,ns,eq,_,sub,rfl,_,_⟩ := h.call rfl
  rw [List.append_nil] at eq; subst part
  change r ∈ rulesLegacyOctalEscapeSequence at mem
  simp only [rulesLegacyOctalEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,_,_,_,look,_⟩ := sub.split
    obtain ⟨rfl,_,bad⟩ := look.look
    contradiction
  · obtain ⟨_,_,_,oct,look,rfl⟩ := sub.split
    obtain ⟨rfl,rfl,_⟩ := look.look
    obtain ⟨mem,rfl⟩ := octalDigit oct
    obtain ⟨n,b⟩ := p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    change n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      refine ⟨.literal (some _),⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun r => ⟨_,rfl⟩⟩
  all_goals exact (sub.notTwo rfl rfl rfl rfl).elim

end Ecma262.RegExp.Reader.Leading.Inverse
