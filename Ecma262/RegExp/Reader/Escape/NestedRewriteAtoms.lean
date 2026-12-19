module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteRows

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed Respell.Mixed.Context UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev rawNode (p : CodePoint) (ρ : Env) :=
  Node.production .PatternCharacter (input [p]) ρ
    [basic .SourceCharacter [p] [.terminal (input [p])]]

abbrev rawAtom (k : Context) (p : CodePoint) :=
  Node.production .Atom (input [p]) k.env [rawNode p baseEnv]

def Literal (k : Context) (p : CodePoint) : Prop :=
  ∃ cs, Builds k k.env [.call .Atom pass] (chunk p)
      [.production .Atom (input (chunk p)) k.env cs] ∧
    Edit (rawAtom k p) (.production .Atom (input (chunk p)) k.env cs)

variable {k : Context} {p : CodePoint}

private theorem escaped (k : Context) (ps : Source) (children : List Node)
    (read : Single k k.atomEnv .CharacterEscape single ps children) :
    Builds k k.env [.call .Atom pass] (92 :: ps)
      [.production .Atom (input (92 :: ps)) k.env (escChildren k ps children)] := by
  apply through
  refine wrap [.chars [92],.call .AtomEscape atomArgs] (.tail _ (.tail _ (.head _))) (by decide) ?_
  rw [k.same]
  refine Builds.plus (termChars [92]) ?_
  exact wrap [.call .CharacterEscape single] (by rw [k.atom_escape_rules]; exact .tail _ (.tail _ (.head _)))
    (by decide) read

private theorem slash (u : k.unicode = true) : Literal k 47 := by
  let id := prod k k.charEnv .IdentityEscape single [47] [.terminal (input [47])]
  refine ⟨_,escaped k [47] [id] ?_,?_⟩
  · refine wrap [.call .IdentityEscape single] (by rw [k.char_escape_rules];decide)
      (by decide) ?_
    refine rule ⟨[(.UnicodeMode,true)],[.chars [47]],.always⟩
      (by rw [k.identity_rules];exact .tail _ (.head _)) ?_ rfl
      (fun _ => k.unranked (by decide)) (termChars [47])
    rintro p b mem; obtain ⟨⟩ := List.mem_singleton.mp mem
    exact k.mode.trans u
  exact ⟨⟨.literal rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    by intros;rfl⟩,by intros;rfl⟩

private theorem control (k : Context) (letter : CodePoint) (allowed : letter = 110 ∨ letter = 114) :
    Literal k (if letter = 110 then 10 else 13) := by
  let ch := basic .ControlEscape [letter] [.terminal (input [letter])]
  have read : Single k k.atomEnv .CharacterEscape single [letter] [ch] := by
    refine wrap [.call .ControlEscape []] (by rw [k.char_escape_rules];exact .head _)
      (by decide) ?_
    refine wrap [.chars [letter.val]] ?_ (by decide) (termChars [letter])
    change _ ∈ rulesControlEscape
    rcases allowed with rfl|rfl <;> decide
  have built := escaped k [letter] [ch] read
  rcases allowed with rfl|rfl <;>
    exact ⟨_,built,⟨.literal rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      by intros;rfl⟩,by intros;rfl⟩

private theorem unicode (k : Context) (last : CodePoint) (ok : last = 56 ∨ last = 57) :
    Literal k (if last = 56 then 8232 else 8233) := by
  let node := prod k k.charEnv .RegExpUnicodeEscapeSequence single (117 :: quad last) (quadChildren k last)
  have read : Single k k.atomEnv .CharacterEscape single (117 :: quad last) [node] :=
    wrap [.call .RegExpUnicodeEscapeSequence single]
      (by rw [k.char_escape_rules];decide) (by decide) (readEscape k ok)
  have built := escaped k (117 :: quad last) [node] read
  unfold node quadChildren at built
  split at built <;> rcases ok with rfl|rfl <;>
    exact ⟨_,built,⟨.literal rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      by intros;rfl⟩,by intros;rfl⟩

theorem literal (u : k.unicode = true) (plain : [p.val] ∉ SyntaxCharacter) : Literal k p := by
  by_cases slashChar : p.val = 47
  · rw [show p = 47 from Fin.ext slashChar];exact slash u
  by_cases lf : p.val = 10
  · rw [show p = 10 from Fin.ext lf];exact control k 110 (.inl rfl)
  by_cases cr : p.val = 13
  · rw [show p = 13 from Fin.ext cr];exact control k 114 (.inr rfl)
  by_cases ls : p.val = 8232
  · rw [show p = 8232 from Fin.ext ls];exact unicode k 56 (.inl rfl)
  by_cases ps : p.val = 8233
  · rw [show p = 8233 from Fin.ext ps];exact unicode k 57 (.inr rfl)
  unfold Literal
  rw [show chunk p = [p] by unfold chunk; split <;> first | rfl | contradiction]
  refine ⟨[rawNode p baseEnv],through k .Atom _ ?_,.fixed _,by intros;rfl⟩
  refine wrap [.call .PatternCharacter []] (.head _) (by decide) ?_
  change Single k (bindArgs k.cfg k.env pass) .PatternCharacter [] [p] _
  refine rule ⟨[],[.call .SourceCharacter []],.exclude SyntaxCharacter⟩ (.head _) (by simp)
    ?_ (fun _ => k.unranked (by decide)) (sourceChar k baseEnv p)
  change (!SyntaxCharacter.contains [p.val]) = true
  simp [plain]

end Ecma262.RegExp.Reader.NestedRewrite
