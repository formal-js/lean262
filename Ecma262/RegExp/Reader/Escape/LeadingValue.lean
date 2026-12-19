module

public import Ecma262.RegExp.Reader.Escape.LeadingCharacters

@[expose] public section

namespace Ecma262.RegExp.Reader.Leading.Inverse
open Grammar PatternGrammar Respell
open Respell.AnnexMixed
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {cs : List Node} {p : CodePoint}

theorem control (read : Hit [.call .ControlEscape []] (input [p]) [] cs) :
    EscapeGood p [prod .CharacterEscape [p] cs] := by
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,_⟩ := read.call rfl
  rw [List.append_nil] at e; subst part
  change r ∈ rulesControlEscape at mem
  simp only [rulesControlEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals
    obtain ⟨h,rfl⟩ := sub.char
    refine ⟨.literal (some (characterEscape p.val)),
      ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro record;rw [h];exact ⟨_,rfl⟩

theorem character (small : p.val < 65536)
    (read : Hit [.call .CharacterEscape charArgs] (input [p]) [] cs) : EscapeGood p cs := by
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,_⟩ := read.call rfl
  rw [List.append_nil] at e; subst part
  change r ∈ rulesCharacterEscape_B at mem
  simp only [rulesCharacterEscape_B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact control sub
  · exact (sub.notTwo rfl rfl rfl rfl).elim
  · obtain ⟨_,_,_,zero,look,rfl⟩ := sub.split
    obtain ⟨rfl,rfl,_⟩ := look.look
    obtain ⟨_,rfl⟩ := zero.char
    exact ⟨.literal (some 0),⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩
  · exact (noHex sub.raw).elim
  · exact (noUnicode sub.raw).elim
  · exact legacy sub
  · exact identity small sub

theorem classValue (read : Hit [.call .CharacterClassEscape single] (input [p]) [] cs) :
    EscapeGood p cs := by
  obtain ⟨r,mem,part,ns,e,_,sub,rfl,_,on⟩ := read.call rfl
  rw [List.append_nil] at e; subst part
  change r ∈ rulesCharacterClassEscape at mem
  simp only [rulesCharacterClassEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact False.elim (Bool.noConfusion (on _ _ (.head _))) | skip
  all_goals
    obtain ⟨h,rfl⟩ := sub.char
    obtain ⟨n,hn⟩ := p
    simp only at h
    subst n
    exact ⟨.escape true (prod .CharacterClassEscape _ [.terminal _]),
      ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩

theorem atomValue (small : p.val < 65536)
    (read : Hit [.call .AtomEscape atomArgs] (input [p]) [] cs) :
    Good (ordinary [92,p] (.terminal (input [92]) :: cs)) := by
  obtain ⟨r,mem,part,ns,e,matchRule,sub,rfl,_,on⟩ := read.call rfl
  rw [List.append_nil] at e; subst part
  change r ∈ rulesAtomEscape_B at mem
  simp only [rulesAtomEscape_B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact Bool.noConfusion (on _ _ (.head _))
  · exact (noDecimal matchRule).elim
  · exact classValue sub
  · exact character small sub
  · exact Bool.noConfusion (on _ _ (.head _))

end Ecma262.RegExp.Reader.Leading.Inverse
