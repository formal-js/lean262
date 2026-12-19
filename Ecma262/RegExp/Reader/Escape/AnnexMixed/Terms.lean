module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Build

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed
open Grammar PatternGrammar
open Mixed (locations operand sequence Simple chunk quad quadNode hdigit)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def early (root node : Node) :=
  node.fold fun n below => validPatternNode true false root 0 n && below.all id

/-- GroupName controls Annex B's second parse, independently of the
group-specifier and capture checks in the compilation proof. -/
structure Represents (node : Node) (s : Shape) : Prop where
  counted : countLeftCapturingParensWithin node = 0
  free : ∀ path, locations node path = []
  unnamed : node.contains .GroupName = false
  valid : ∀ root, early root node = true
  meaning : ∀ root path, (describe root true node path).map Subtype.val = some s

theorem Represents.names {node : Node} {s : Shape} (h : Represents node s) :
    captureNames node = some [] := by
  have no : locatedNodes .GroupSpecifier node = [] := h.free []
  rw [captureNames,namedGroups,no];rfl

abbrev Term (p : CodePoint) (xs : Source) :=
  ∃ node, Builds [.call .Term pass] xs [node] ∧ Represents node (operand p)

def excluded : List (List Nat) :=
  [[94],[36],[92],[46],[42],[43],[63],[40],[41],[91],[124]]

theorem anchor (p : CodePoint) (ha : p = 94 ∨ p = 36) : Term p [p] := by
  let node := prod .Assertion [p] [.terminal (input [p])]
  have read : Single .Assertion assertArgs [p] [.terminal (input [p])] := by
    rcases ha with rfl|rfl
    · exact ranked 0 rulesAssertion_B[0] (List.getElem_mem ..) rfl noConditions rfl rfl rfl (chars [94])
    · exact ranked 1 rulesAssertion_B[1] (List.getElem_mem ..) rfl noConditions rfl rfl rfl (chars [36])
  refine ⟨prod .Term [p] [node],?_,?_⟩
  · apply ranked 4 rulesTerm_B[4] (List.getElem_mem ..) rfl off rfl rfl _ read
    rfl
  · rcases ha with rfl|rfl <;> exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

abbrev ordinary (xs : Source) (cs : List Node) := prod .Term xs [prod .ExtendedAtom xs cs]

theorem normal {xs : Source} {cs : List Node}
    (ok : ((productions grammar .Term).take 6).all (blocked (xs.map Fin.val)))
    (atom : Single .ExtendedAtom named xs cs) : Builds [.call .Term pass] xs [ordinary xs cs] :=
  ranked 6 rulesTerm_B[6] (List.getElem_mem ..) rfl off rfl rfl ok atom

theorem dot : Term 46 [46] := by
  have atom : Single .ExtendedAtom named [46] [.terminal (input [46])] :=
    ranked 0 rulesExtendedAtom[0] (List.getElem_mem ..) rfl noConditions rfl rfl rfl (chars [46])
  exact ⟨_,normal rfl atom,⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩

theorem plain_letter (p : CodePoint) (h : [p.val] ∉ SyntaxCharacter) : Term p [p] := by
  let children := [prod .SourceCharacter [p] [.terminal (input [p])]]
  let node := prod .ExtendedPatternCharacter [p] children
  simp [SyntaxCharacter] at h
  have read : Single .ExtendedPatternCharacter [] [p] children := by
    refine ranked 0 rulesExtendedPatternCharacter[0] (List.getElem_mem ..)
      rfl noConditions ?_ rfl rfl (source p)
    change (!excluded.contains [p.val]) = true
    simp [excluded,h]
  have atom : Single .ExtendedAtom named [p] [node] := by
    refine ranked 8 rulesExtendedAtom[8] (List.getElem_mem ..) rfl noConditions rfl rfl ?_ read
    change (rulesExtendedAtom.take 8).all (blocked [p.val]) = true
    simp [rulesExtendedAtom,blocked,quantified,starts,start,AnnexAudit.Priority.initial,
      clash,List.isPrefixOf,h];grind
  have usable : ((productions grammar .Term).take 6).all (blocked [p.val]) := by
    change (rulesTerm_B.take 6).all (blocked [p.val]) = true
    simp [rulesTerm_B,blocked,quantified,starts,start,AnnexAudit.Priority.initial,
      clash,List.isPrefixOf,h];grind
  have lit : operand p = .literal (some p.val) := by simp [operand,h]
  exact ⟨_,normal usable atom,by rw [lit];exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩

theorem plain (p : CodePoint) (h : Simple p.val) : Term p [p] := by
  by_cases period : p.val = 46
  · rw [show p = 46 from Fin.ext period];exact dot
  by_cases assertion : p.val = 94 ∨ p.val = 36
  · exact anchor p (assertion.imp Fin.ext Fin.ext)
  apply plain_letter
  simp [Simple] at h
  simp [SyntaxCharacter];grind


abbrev escChildren (ps : Source) (children : List Node) :=
  [Node.terminal (input [92]),prod .AtomEscape ps [prod .CharacterEscape ps children]]

theorem escape {ps : Source} {children : List Node}
    (allowed : ((productions grammar .Term).take 6).all (blocked ((92 :: ps).map Fin.val)))
    (earlier : ((productions grammar .AtomEscape).take 3).all (blocked (ps.map Fin.val)))
    (ch : Single .CharacterEscape charArgs ps children) :
    Builds [.call .Term pass] (92 :: ps) [ordinary (92 :: ps) (escChildren ps children)] := by
  have atomEscape : Single .AtomEscape atomArgs ps [prod .CharacterEscape ps children] :=
    ranked 3 rulesAtomEscape_B[3] (List.getElem_mem ..) rfl noConditions rfl rfl earlier ch
  refine normal allowed ?_
  exact ranked 1 rulesExtendedAtom[1] (List.getElem_mem ..) rfl noConditions rfl rfl rfl
    (Builds.plus (chars [92]) atomEscape)

theorem slash : Term 47 [92,47] := by
  let node := prod .SourceCharacter [47] [.terminal (input [47])]
  have id : Single .SourceCharacterIdentityEscape named [47] [node] :=
    ranked 0 rulesSourceCharacterIdentityEscape[0] (List.getElem_mem ..)
      rfl off rfl rfl rfl (source 47)
  let child := prod .SourceCharacterIdentityEscape [47] [node]
  have identity : Single .IdentityEscape charArgs [47] [child] :=
    ranked 2 rulesIdentityEscape_B[2] (List.getElem_mem ..) rfl off rfl rfl rfl id
  have ch : Single .CharacterEscape charArgs [47] [prod .IdentityEscape [47] [child]] :=
    ranked 6 rulesCharacterEscape_B[6] (List.getElem_mem ..) rfl noConditions rfl rfl rfl identity
  exact ⟨_,escape rfl rfl ch,⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩

theorem control (letter : CodePoint) (valid : letter = 110 ∨ letter = 114) :
    Term (if letter = 110 then 10 else 13) [92,letter] := by
  have sub : Single .ControlEscape [] [letter] [.terminal (input [letter])] := by
    refine plainRule [.chars [letter.val]] ?_ rfl rfl (chars [letter])
    change _ ∈ rulesControlEscape
    rcases valid with rfl|rfl <;> decide
  let control := prod .ControlEscape [letter] [.terminal (input [letter])]
  have ch : Single .CharacterEscape charArgs [letter] [control] :=
    ranked 0 rulesCharacterEscape_B[0] (List.getElem_mem ..) rfl noConditions rfl rfl rfl sub
  refine ⟨_,escape ?_ ?_ ch,?_⟩
  · rcases valid with rfl|rfl <;> rfl
  · rcases valid with rfl|rfl <;> rfl
  · rcases valid with rfl|rfl <;> exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem hex (p : CodePoint) (mem : p ∈ [48,50,56,57]) :
    Builds [.call .HexDigit []] [p] [hdigit p] := by
  change Single .HexDigit [] [p] _
  refine plainRule [.chars [p.val]] ?_ rfl rfl (chars [p])
  change _ ∈ rulesHexDigit
  simp at mem
  rcases mem with rfl|rfl|rfl|rfl <;> decide

theorem read_quad {p : CodePoint} (h : p = 56 ∨ p = 57) :
    Builds [.call .Hex4Digits []] (quad p) [quadNode p] := by
  change Single .Hex4Digits [] (quad p) _
  apply plainRule _ (.head _) rfl rfl
  exact Builds.plus (hex 50 (by decide)) (Builds.plus (hex 48 (by decide))
    (Builds.plus (hex 50 (by decide)) (hex p (by rcases h with rfl|rfl <;> decide))))

def uniChildren (p : CodePoint) := [Node.terminal (input [117]),quadNode p]

theorem unicodeChar {p : CodePoint} (last : p = 56 ∨ p = 57) :
    Single .CharacterEscape charArgs (117 :: quad p)
      [prod .RegExpUnicodeEscapeSequence (117 :: quad p) (uniChildren p)] := by
  have esc : Single .RegExpUnicodeEscapeSequence single (117 :: quad p) (uniChildren p) :=
    ranked 4 rulesRegExpUnicodeEscapeSequence[4] (List.getElem_mem ..) rfl off rfl rfl rfl
      (Builds.plus (chars [117]) (read_quad last))
  exact ranked 4 rulesCharacterEscape_B[4] (List.getElem_mem ..) rfl noConditions rfl rfl rfl esc

theorem unicodeTerm {p : CodePoint} (last : p = 56 ∨ p = 57) :
    Term (if p = 56 then 8232 else 8233) (92 :: 117 :: quad p) := by
  refine ⟨_,escape rfl rfl (unicodeChar last),?_⟩
  rcases last with rfl|rfl <;> exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem escaped (p : CodePoint) (ok : Simple p.val) : Term p (chunk p) := by
  unfold chunk
  split
  · rename_i h;rw [show p = 47 from Fin.ext h];exact slash
  · rename_i h;rw [show p = 10 from Fin.ext h];exact control 110 (.inl rfl)
  · rename_i h;rw [show p = 13 from Fin.ext h];exact control 114 (.inr rfl)
  · rename_i h;rw [show p = 8232 from Fin.ext h];exact unicodeTerm (p := 56) (.inl rfl)
  · rename_i h;rw [show p = 8233 from Fin.ext h];exact unicodeTerm (p := 57) (.inr rfl)
  · exact plain p ok

end Ecma262.RegExp.Reader.Respell.AnnexMixed
