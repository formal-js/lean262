module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteObserved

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

abbrev directNode (p : CodePoint) :=
  basic .SourceCharacter [p] [.terminal (input [p])]

abbrev raw (nt : NT) (ρ : Env) (p : CodePoint) :=
  Node.production nt (input [p]) ρ [directNode p]

abbrev represented (k : Context) (ρ : Env) (nt : NT) (args : List Argument) (p : CodePoint) :=
  ∃ cs, Single k ρ nt args (chunk p) cs ∧
    Same nt (raw nt (bindArgs k.cfg ρ args) p) (prod k ρ nt args (chunk p) cs)

abbrev forced : List Argument := [.on .UnicodeMode]

abbrev Read (k : Context) (ps : Source) (xs : List Node) :=
  ∀ ρ args, (args = single ∨ args = forced) → bindArgs k.cfg ρ args .UnicodeMode = true →
    Single k ρ .CharacterEscape args ps xs

abbrev escNode (k : Context) (ps : Source) (xs : List Node) :=
  Node.production .CharacterEscape (input ps) k.charEnv xs

private theorem unicode_env (u : k.unicode = true) (a : args = single ∨ args = forced)
    (mode : bindArgs k.cfg ρ args .UnicodeMode = true) : bindArgs k.cfg ρ args = k.charEnv := by
  obtain ⟨annex,uni,sets,proof⟩ := k
  change uni = true at u
  subst uni
  rcases a with rfl|rfl <;> cases sets <;> funext p <;> cases p <;> first | rfl | exact mode

abbrev ordinaryChildren (k : Context) (ρ : Env) (ps : Source) (xs : List Node) :=
  [Node.terminal (input [92]),prod k ρ .ClassEscape single ps [escNode k ps xs]]

abbrev vChildren (k : Context) (ps : Source) (xs : List Node) :=
  [Node.terminal (input [92]),escNode k ps xs]

private theorem normal (u : k.unicode = true) (mode : bindArgs k.cfg ρ args .UnicodeMode = true)
    {ps : Source} (read : Read k ps xs) :
    Single k ρ .ClassAtomNoDash args (92 :: ps)
      (ordinaryChildren k (bindArgs k.cfg ρ args) ps xs) := by
  refine wrap [.chars [92],.call .ClassEscape single] ?_ (by decide) ?_
  · rw [main_rules (c := k.cfg) k.main (by decide)]; exact .tail _ (.head _)
  refine Builds.plus (termChars [92]) ?_
  refine wrap [.call .CharacterEscape single] ?_ (by decide) ?_
  · rw [main_rules (c := k.cfg) k.main (by decide)];exact .tail _ (.tail _ (.tail _ (.head _)))
  have eq := unicode_env (k := k) (ρ := bindArgs k.cfg (bindArgs k.cfg ρ args) single)
    u (.inl rfl) mode
  unfold escNode
  rw [←eq]
  exact read _ _ (.inl rfl) mode

private theorem vmode (u : k.unicode = true) {ps : Source} (read : Read k ps xs) :
    Single k ρ .ClassSetCharacter args (92 :: ps) (vChildren k ps xs) := by
  refine wrap [.chars [92],.call .CharacterEscape forced] (.tail _ (.head _)) (by decide) ?_
  refine Builds.plus (termChars [92]) ?_
  have eq := unicode_env (k := k) (ρ := bindArgs k.cfg ρ args) u (.inr rfl) rfl
  unfold escNode
  rw [←eq]
  exact read _ _ (.inr rfl) rfl

private theorem control (k : Context) (letter : CodePoint) (allowed : letter = 110 ∨ letter = 114) :
    Read k [letter] [basic .ControlEscape [letter] [.terminal (input [letter])]] := by
  intro ρ args _ _
  refine wrap [.call .ControlEscape []] (by rw [k.char_escape_rules];exact .head _)
    (by decide) ?_
  refine wrap [.chars [letter.val]] ?_ (by decide) (termChars [letter])
  change _ ∈ rulesControlEscape
  rcases allowed with rfl|rfl <;> decide

private theorem unicode (u : k.unicode = true) (last : CodePoint) (ok : last = 56 ∨ last = 57) :
    Read k (117 :: quad last) [prod k k.charEnv .RegExpUnicodeEscapeSequence single
      (117 :: quad last) (quadChildren k last)] := by
  intro ρ args a mode
  refine wrap [.call .RegExpUnicodeEscapeSequence single] (by rw [k.char_escape_rules];decide)
    (by decide) ?_
  rw [unicode_env u a mode]
  exact readEscape k ok


/-- A raw line terminator becomes a control or a NonSurrogate
Unicode escape. The /v production has no ClassEscape wrapper. -/
theorem emit_line {p : CodePoint} (u : k.unicode = true)
    (tag : (nt = .ClassAtomNoDash ∧ bindArgs k.cfg ρ args .UnicodeMode = true) ∨
        nt = .ClassSetCharacter)
    (line : p.val ∈ [10,13,8232,8233]) : represented k ρ nt args p := by
  have choices : p = 10 ∨ p = 13 ∨ p = 8232 ∨ p = 8233 := by
    simp at line
    rcases line with e|e|e|e
    · exact .inl (Fin.ext e)
    · exact .inr (.inl (Fin.ext e))
    · exact .inr (.inr (.inl (Fin.ext e)))
    · exact .inr (.inr (.inr (Fin.ext e)))
  have lf := control k 110 (.inl rfl)
  have cr := control k 114 (.inr rfl)
  have ls := unicode u 56 (.inl rfl)
  have ps := unicode u 57 (.inr rfl)
  rw [quadChildren,u,ite_eq_left rfl] at ls ps
  rcases tag with ⟨rfl,mode⟩ | rfl
  · rcases choices with rfl|rfl|rfl|rfl
    all_goals first
      | refine ⟨_,normal u mode lf,?_⟩
      | refine ⟨_,normal u mode cr,?_⟩
      | refine ⟨_,normal u mode ls,?_⟩
      | refine ⟨_,normal u mode ps,?_⟩
    all_goals
      exact ⟨⟨.literal rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
        by intros;rfl⟩,rfl,⟨rfl,rfl,rfl,by intro bad;contradiction⟩⟩
  rcases choices with rfl|rfl|rfl|rfl
  all_goals first
    | refine ⟨_,vmode u lf,?_⟩
    | refine ⟨_,vmode u cr,?_⟩
    | refine ⟨_,vmode u ls,?_⟩
    | refine ⟨_,vmode u ps,?_⟩
  all_goals
    exact ⟨⟨.literal rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      by intros;rfl⟩,rfl,⟨rfl,rfl,rfl,by intro bad;contradiction⟩,rfl⟩
end Ecma262.RegExp.Reader.ClassRewrite
