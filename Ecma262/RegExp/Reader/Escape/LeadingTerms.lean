module

public import Ecma262.RegExp.Reader.Escape.LeadingPriority

@[expose] public section

namespace Ecma262.RegExp.Reader.Leading
open Grammar PatternGrammar Respell
open Respell.AnnexMixed Respell.AnnexMixed.Compact

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Compiles (s : Shape) := ∀ record : Record .bmp, ∃ f, s.denote record .forward = some f

def Reads (nt : NT) (tail : Grammar.Stream) (xs : Source) :=
  ∃ t s, BuildsAt tail [.call nt pass] xs [t] ∧ Represents t s ∧ Compiles s

variable {p : CodePoint} {ns : List Node}

theorem asAtom (notAssertion : p.val ∉ [98,66]) (a : Read [] .AtomEscape atomArgs [p] ns) :
    BuildsAt [] [.call .Term pass] [92,p] [ordinary [92,p] [.terminal (input [92]),prod .AtomEscape [p] ns]] := by
  refine build rulesTerm_B[6] (List.getElem_mem ..) rfl off rfl (termPriority notAssertion) ?_
  exact rankedAt 1 rulesExtendedAtom[1] (List.getElem_mem ..) rfl noConditions rfl rfl rfl
    (plus (Compact.literal [92]) a)

theorem asCharacter (notAssertion : p.val ∉ [98,66]) (notClass : p.val ∉ [100,68,115,83,119,87])
    (a : Read [] .CharacterEscape charArgs [p] ns) :
    BuildsAt [] [.call .Term pass] [92,p] [ordinary [92,p] (escChildren [p] ns)] :=
  asAtom notAssertion (build rulesAtomEscape_B[3] (List.getElem_mem ..) rfl noConditions rfl
    (atomPriority notClass) a)

theorem boundary (h : p.val ∈ [98,66]) : Reads .Term [] [92,p] := by
  have a : Read [] .Assertion assertArgs [92,p] [.terminal (input [92,p])] := by
    rcases List.mem_cons.mp h with left|right
    · cases show p = 98 from Fin.ext left
      exact rankedAt 2 rulesAssertion_B[2] (List.getElem_mem ..) rfl noConditions rfl rfl rfl
        (Compact.literal [92,98])
    · cases show p = 66 from Fin.ext (List.mem_singleton.mp right)
      exact rankedAt 3 rulesAssertion_B[3] (List.getElem_mem ..) rfl noConditions rfl rfl rfl
        (Compact.literal [92,66])
  refine ⟨_,.anchor [92,p.val],rankedAt 4 rulesTerm_B[4] (List.getElem_mem ..) rfl off rfl rfl rfl a,
    ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
  intro r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h <;> rw [h] <;> exact ⟨_,rfl⟩

theorem classEscape (h : p.val ∈ [100,68,115,83,119,87]) : Reads .Term [] [92,p] := by
  let node := prod .CharacterClassEscape [p] [.terminal (input [p])]
  have sub : Read [] .CharacterClassEscape single [p] [.terminal (input [p])] := by
    refine unranked [.chars [p.val]] ?_ rfl rfl (Compact.literal [p])
    change _ ∈ rulesCharacterClassEscape
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  have atom : Read [] .AtomEscape atomArgs [p] [node] := by
    refine build rulesAtomEscape_B[2] (List.getElem_mem ..) rfl noConditions rfl ?_ sub
    intro _
    refine ⟨rulesAtomEscape_B.take 2,rulesAtomEscape_B.drop 3,rfl,?_⟩
    intro r mem
    change r ∈ [rulesAtomEscape_B[0],rulesAtomEscape_B[1]] at mem
    rcases List.mem_cons.mp mem with rfl|last
    · exact fun h => Bool.noConfusion (h.1 _ _ (.head _))
    · cases List.mem_singleton.mp last; exact noDecimal
  refine ⟨_,.escape true node,asAtom ?_ atom,⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
  · simp at h ⊢;grind
  · intro r
    unfold node
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    obtain ⟨n,b⟩ := p
    change n = 100 ∨ n = 68 ∨ n = 115 ∨ n = 83 ∨ n = 119 ∨ n = 87 at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem controlEscape (h : p.val ∈ [102,110,114,116,118]) : Reads .Term [] [92,p] := by
  have sub : Read [] .ControlEscape [] [p] [.terminal (input [p])] := by
    refine unranked [.chars [p.val]] ?_ rfl rfl (Compact.literal [p])
    change _ ∈ rulesControlEscape
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h <;> rw [h] <;> decide
  have ch : Read [] .CharacterEscape charArgs [p] [prod .ControlEscape [p] [.terminal (input [p])]] :=
    rankedAt 0 rulesCharacterEscape_B[0] (List.getElem_mem ..) rfl noConditions rfl rfl rfl sub
  refine ⟨_,.literal (some (characterEscape p.val)),asCharacter ?_ ?_ ch,
    ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
  · simp at h ⊢;grind
  · simp at h ⊢;grind
  · intro r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h <;> rw [h] <;> exact ⟨_,rfl⟩



theorem nul : Reads .Term [] [92,48] := by
  have ch : Read [] .CharacterEscape charArgs [48] [.terminal (input [48])] := by
    refine rankedAt 2 rulesCharacterEscape_B[2] (List.getElem_mem ..) rfl noConditions rfl rfl rfl ?_
    intro body finish d good
    exact ⟨.chars (ps := [48]) (ts := []) rfl (.look rfl d),good,rfl⟩
  exact ⟨_,.literal (some 0),asCharacter (by decide) (by decide) ch,
    ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨_,rfl⟩⟩

theorem octal (h : p.val ∈ [49,50,51,52,53,54,55]) : Reads .Term [] [92,p] := by
  let digit := prod .OctalDigit [p] [.terminal (input [p])]
  have oct : Read [] .OctalDigit [] [p] [.terminal (input [p])] := by
    refine unranked [.chars [p.val]] ?_ rfl rfl (Compact.literal [p])
    change _ ∈ rulesOctalDigit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h <;> rw [h] <;> decide
  have nz : Read [] .NonZeroOctalDigit [] [p] [digit] := by
    refine build rulesNonZeroOctalDigit[0] (List.getElem_mem ..) rfl noConditions ?_ (by intro;contradiction) oct
    change (![[48]].contains [p.val]) = true
    simp at h ⊢;grind
  let seq := prod .LegacyOctalEscapeSequence [p] [prod .NonZeroOctalDigit [p] [digit]]
  have sub : Read [] .LegacyOctalEscapeSequence [] [p] [prod .NonZeroOctalDigit [p] [digit]] := by
    refine unranked _ (.tail _ (.head _)) rfl rfl ?_
    intro body finish d good
    exact nz (Derivation.look (b := false) (alts := [[.word OctalDigit]]) rfl d) good
  have ch : Read [] .CharacterEscape charArgs [p] [seq] := by
    refine rankedAt 5 rulesCharacterEscape_B[5] (List.getElem_mem ..) rfl off rfl rfl ?_ sub
    change (rulesCharacterEscape_B.take 5).all (Bound.absent [p.val]) = true
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h <;> rw [h] <;> rfl
  refine ⟨_,.literal (characterValue (prod .CharacterEscape [p] [seq])),asCharacter ?_ ?_ ch,
      ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
  · simp at h ⊢;grind
  · simp at h ⊢;grind
  · intro r
    unfold seq digit
    obtain ⟨n,b⟩ := p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    change n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem identity (small : p.val < 65536) (notAssertion : p.val ∉ [98,66])
    (notClass : p.val ∉ [100,68,115,83,119,87]) (notControl : p.val ∉ [102,110,114,116,118])
    (notC : p.val ≠ 99) (notNul : p.val ≠ 48) (notOctal : p.val ∉ [49,50,51,52,53,54,55]) :
    Reads .Term [] [92,p] := by
  let child := prod .SourceCharacter [p] [.terminal (input [p])]
  have raw : Read [] .SourceCharacter [] [p] [.terminal (input [p])] := by
    apply unranked [.char .any] (.head _) rfl rfl
    intro body finish d good
    exact ⟨.char (p := p) rfl d,good,rfl⟩
  have id : Read [] .SourceCharacterIdentityEscape named [p] [child] := by
    refine rankedAt 0 rulesSourceCharacterIdentityEscape[0] (List.getElem_mem ..)
      rfl off ?_ rfl rfl raw
    change (![[99]].contains [p.val]) = true
    simp [notC]
  let node := prod .SourceCharacterIdentityEscape [p] [child]
  have esc : Read [] .IdentityEscape charArgs [p] [node] :=
    rankedAt 2 rulesIdentityEscape_B[2] (List.getElem_mem ..) rfl off rfl rfl rfl id
  have ch : Read [] .CharacterEscape charArgs [p] [prod .IdentityEscape [p] [node]] := by
    refine build rulesCharacterEscape_B[6] (List.getElem_mem ..) rfl noConditions rfl ?_ esc
    intro _
    refine ⟨rulesCharacterEscape_B.take 6,[],rfl,?_⟩
    intro rule mem
    change rule ∈ [rulesCharacterEscape_B[0],rulesCharacterEscape_B[1],rulesCharacterEscape_B[2],
      rulesCharacterEscape_B[3],rulesCharacterEscape_B[4],rulesCharacterEscape_B[5]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    case inr.inr.inr.inl => rintro ⟨_,_,_,_,_,hit⟩; exact noHex hit
    case inr.inr.inr.inr.inl => rintro ⟨_,_,_,_,_,hit⟩; exact noUnicode hit
    all_goals
      apply Bound.exclude (ps := [p]) (tail := [])
      simp [rulesCharacterEscape_B,Bound.absent,starts,start,clash,List.isPrefixOf]
      simp at notControl notOctal
      grind
  refine ⟨_,.literal (some p.val),asCharacter notAssertion notClass ch,
    ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
  intro r
  change ∃ f, characterMatcher (d := .forward) r p.val = some f
  simp [characterMatcher,small]

theorem completeTerm (small : p.val < 65536) (notC : p.val ≠ 99) : Reads .Term [] [92,p] := by
  by_cases a : p.val ∈ [98,66]
  · exact boundary a
  by_cases b : p.val ∈ [100,68,115,83,119,87]
  · exact classEscape b
  by_cases c : p.val ∈ [102,110,114,116,118]
  · exact controlEscape c
  by_cases d : p.val = 48
  · cases show p = 48 from Fin.ext d; exact nul
  by_cases e : p.val ∈ [49,50,51,52,53,54,55]
  · exact octal e
  exact identity small a b c notC d e

end Ecma262.RegExp.Reader.Leading
