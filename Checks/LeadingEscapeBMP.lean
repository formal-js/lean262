import Ecma262.RegExp.Reader.Escape.LeadingEscape

namespace Checks.LeadingEscapeBMP
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.Reader
open Ecma262.RegExp.Reader.Respell
open Ecma262.RegExp.Reader.Leading

/-- The displayed text agrees at every step of a repeated lookup,
including a changed optimization budget and an already populated cache. -/
theorem replay (u : Unit16) (ok : Admissible u) (a b c : Nat) :
    ∃ tree, (totalParsePattern true (source u) JSString.empty a).val = some tree ∧
      let slots : Slots := ⟨source u,JSString.empty,tree,true⟩
      (display slots b).map Subtype.val = some (source u) ∧
      (display slots c (some (source u))).map Subtype.val = some (source u) := by
  obtain ⟨_,_,_,tree,parsed,_,shown⟩ := leadingEscapeBMP u ok a b
  exact ⟨tree,parsed,shown,display_reuse shown⟩

/-- The four forbidden units are accepted as constructor patterns.
They cannot remain unescaped line terminators in a displayed literal. -/
theorem lines (u : Unit16) (line : u.val ∈ [10,13,8232,8233]) (budget : Nat) :
    ∃ tree, (totalParsePattern true (source u) JSString.empty budget).val = some tree ∧
      Ready ⟨source u,JSString.empty,tree,true⟩ ∧
      ¬EscapePattern ⟨source u,JSString.empty,tree,true⟩ (source u) := by
  obtain ⟨tree,eq,ok⟩ := reader u (flags := JSString.empty) ⟨rfl,rfl,rfl⟩ budget
  exact ⟨tree,eq,ok,fun pass => ((permitted (slots := ⟨source u,JSString.empty,tree,true⟩)
    (u := u) rfl).mp pass).2 line⟩

theorem surrogates (u : Unit16) (highOrLow : 0xd800 ≤ u.val ∧ u.val ≤ 0xdfff) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (Leading.spelling u JSString.empty),
      isValidRegularExpressionLiteral true (root d) ∧
        (root d).regExpLiteral = some (source u,JSString.empty) := by
  exact valid ⟨rfl,rfl,rfl⟩ (by simp [Admissible];omega)

theorem punctuation (u : Unit16) (special : u.val ∈ [42,47,92,43,63,40,41,91,93,123,125])
    (budget : Nat) :
    ∃ tree, (totalParsePattern true (source u) JSString.empty budget).val = some tree ∧
      (display ⟨source u,JSString.empty,tree,true⟩ budget).map Subtype.val = some (source u) := by
  have ok : Admissible u := by simp [Admissible] at special ⊢;omega
  obtain ⟨_,_,_,tree,eq,_,shown⟩ := leadingEscapeBMP u ok budget budget
  exact ⟨tree,eq,shown⟩

section
open Ecma262.RegExp.Reader.Respell.AnnexMixed

/-- A concrete distinction between the deterministic display policy and
the specification's per-pattern choice. A raw tab and backslash-t are
different spellings with the exact same compiled matcher. -/
theorem twoSpellings (budget : Nat) :
    ∃ tree, let slots := bmp (Leading.source 116) JSString.empty tree
      EscapePattern slots (Leading.source 116) ∧
      EscapePattern slots ⟨[9],by decide⟩ ∧
      Leading.source 116 ≠ ⟨[9],by decide⟩ ∧
      (display slots budget).map Subtype.val = some (Leading.source 116) := by
  have tab : Term 9 [92,116] := by
    have ctl : Single .ControlEscape [] [116] [.terminal (input [116])] :=
      plainRule [.chars [116]] (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl (chars [116])
    have ch : Single .CharacterEscape charArgs [116] [prod .ControlEscape [116] [.terminal (input [116])]] :=
      ranked 0 rulesCharacterEscape_B[0] (List.getElem_mem ..) rfl noConditions rfl rfl rfl ctl
    exact ⟨_,AnnexMixed.escape rfl rfl ch,⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩
  have calm : Calm [92,116] := by intro n h;simp at h ⊢;omega
  obtain ⟨tree,parsed,meaning⟩ := success_alt (snoc empty_alt tab) calm
  obtain ⟨other,good,rep⟩ := plain_success (ps := [9]) (by
    intro p mem; cases List.mem_singleton.mp mem; unfold Mixed.Simple; decide)
  let slots := bmp (Leading.source 116) JSString.empty tree
  have ready : Ready slots := allParses (u := 116) (flags := JSString.empty) ⟨rfl,rfl,rfl⟩ parsed
  have ok : Admissible 116 := by decide
  refine ⟨tree,(permitted (slots := slots) rfl).mpr ⟨ready,ok⟩,?_,by decide,
    (unchanged (slots := slots) rfl budget none).mpr ⟨ready,ok,.inl rfl⟩⟩
  apply CanDisplay.sound ready
  refine ⟨Printable.lexical ?_ rfl,other,good,.inr (.inr
    ⟨meaning.counted.trans rep.counted.symm,meaning.names.trans rep.names.symm,.inl ?_⟩)⟩
  · exact ⟨[9],[],rfl,.plain 9 (by decide) (by decide) (by decide),.nil⟩
  · change (shape true tree).isSome = true ∧ shape true tree = shape true other
    rw [meaning.shape_eq,rep.shape_eq]
    exact ⟨rfl,rfl⟩

end

end Checks.LeadingEscapeBMP
