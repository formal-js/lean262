module

public import Ecma262.Grammar.TriviaAudit.Tokens
public import Ecma262.RegExp.CharSet.Compile
public import Ecma262.Grammar.StringNumeric

@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

open FormatControls ASI

theorem whitespace (w : White p) (ordinary : first = true → ¬Web c) :
    Lexed c goal args before first pending ((r,t)::gs) (p::src) ts marks ↔
      lexicalContext c goal args before first r t ∧
      Lexed c goal args before false (pending ++ [p]) gs src ts marks := by
  have cond : chooseGoal first r t = .initial → (c.annexB && !c.moduleGoal) = false := by
    intro h
    cases first
    · cases r <;> cases t <;> contradiction
    · exact Bool.eq_false_iff.mpr (ordinary rfl)
  exact discard (white_longest c _ w _ cond) (.inl ((white_lexical c p src src).mpr ⟨w,rfl⟩))

theorem white_not_line (w : White p) : ¬Line p :=
  fun h => Bool.false_ne_true (w.plain.no_line.symm.trans (point.mpr h))

theorem no_hash_after_white (w : White p) (ordinary : ¬Web c) :
    ¬Lexed c goal args before true pending gs (p::35::33::src) ts marks := by
  intro scan
  cases gs with
  | nil => cases scan
  | cons g gs =>
    cases g
    exact no_late_hashbang ((whitespace w (fun _ => ordinary)).mp scan).2

/-- Agreement of the lexical whitespace table (including Unicode Zs)
and the four line terminators with the regular-expression escape \s
in every matching mode and for either IgnoreCase flag. -/
theorem regexp_space (c : Config) (m : RegExp.Mode) (ignore : Bool) (ch : m.Character)
    (p : CodePoint) (value : ch.val = p.val) (rest : Source) :
    RegExp.basicClassEscape m ignore 115 = some (RegExp.spaceCharacters m) ∧
    ((RegExp.spaceCharacters m).contains ch ↔
      lexical c .WhiteSpace (p::rest) rest ∨ lexical c .LineTerminator (p::rest) rest) := by
  refine ⟨rfl,?_⟩
  change NumericText.white ch.val = true ↔ _
  rw [value,StringNumeric.white_iff,white_lexical,line]
  simp only [line_iff]
  simp [White,space_agreement,or_assoc]

end Ecma262.Grammar.TriviaAudit
