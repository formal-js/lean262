module

public import Ecma262.Grammar.LexicalDeterminism.FirstDifference

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

/-- The unused context bits at the initial position are immaterial.
Keep the actual chosen lexical goal for each input element. -/
def goals : Bool → List (Bool × Bool) → List Goal
  | _,[] => []
  | first,(r,t) :: more => chooseGoal first r t :: goals false more

/-- One lexical record per input element, before discarding comments,
line terminators, or other whitespace. -/
inductive Elements (c : Config) : List Goal → Source → List Source → Prop
  | nil : Elements c [] [] []
  | cons (step : Longest c g src chunk rest) (tail : Elements c gs rest pieces) :
      Elements c (g :: gs) src (chunk :: pieces)

theorem elements_of_scan (scan : Scan c first pending gs src xs) :
    ∃ pieces, Elements c (goals first gs) src pieces := by
  induction scan with
  | endOfInput => exact ⟨_,.nil⟩
  | emit step _ _ ih | discard step _ _ ih =>
    obtain ⟨_,more⟩ := ih
    exact ⟨_,.cons step more⟩

theorem Elements.reconstruct (a : Elements c gs src pieces) : pieces.flatten = src := by
  induction a with
  | nil => rfl
  | cons step _ ih => rw [List.flatten_cons,ih,←step.parts]

theorem Elements.unique (a : Elements c gs src xs) (b : Elements c gs src ys) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons step _ ih =>
    cases b with
    | cons step' more =>
      obtain ⟨rfl,rfl⟩ := step.unique step'
      rw [ih more]

theorem unique_goals (a : Lexed c goal args before first pending gs src xs ms)
    (b : Lexed c goal args before first pending hs src ys ms) :
    goals first gs = goals first hs := by
  induction a generalizing hs ys with
  | eof =>
    cases b with
    | eof => rfl
    | discard _ step _ _ | emit _ _ step _ _ =>
      exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
  | discard ctx step skip next ih =>
    cases b with
    | eof => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard ctx' other _ more =>
      obtain ⟨rfl,rfl⟩ := trivia_agrees step other skip
      rw [goals,goals,ctx.unique ctx',ih more]
    | emit _ _ other keep _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees step other skip
      exact False.elim (keep skip)
  | emit ctx _ step keep next ih =>
    generalize eq : emitMask _ ++ _ = fixed at b
    cases b with
    | eof => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard _ other skip _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees other step skip
      exact False.elim (keep skip)
    | emit ctx' _ other _ more =>
      obtain ⟨rfl,rfl⟩ := Ecma262.Grammar.ASI.masks_equal _ _ _ _ eq
      obtain ⟨rfl,rfl⟩ := (show _ from step.unique (ctx'.unique ctx ▸ other))
      rw [goals,goals,ctx.unique ctx',ih more]

/-- The two parses have identical actual lexical goals, input-element
boundaries (including all trivia), token streams, ASI masks and
augmented token streams. No equality of the two parse trees is assumed. -/
theorem unique_streams (syn : syntactic goal = true)
    (a : Lexed c goal args [] first [] gs src xs ms)
    (b : Lexed c goal args [] first [] hs src ys ns)
    (p : Parse c goal args us) (q : Parse c goal args vs)
    (x : Steps c goal args [] xs us ms (roles .other p))
    (y : Steps c goal args [] ys vs ns (roles .other q)) :
    goals first gs = goals first hs ∧
    (∀ left right, Elements c (goals first gs) src left →
      Elements c (goals first hs) src right → left = right) ∧
    xs = ys ∧ ms = ns ∧ us = vs := by
  obtain ⟨rfl,rfl⟩ := unique_tokens syn a b p q x y
  have eq := unique_goals a b
  refine ⟨eq,?_,rfl,rfl,a.augmented b x y⟩
  rw [eq]
  exact fun _ _ left right => left.unique right

/-- All complete source trees have the same unaugmented token span,
with identical token text, preceding trivia and line-break flags. -/
theorem text_span (syn : syntactic goal = true)
    (a : Text c goal args src t) (b : Text c goal args src u) : t.span = u.span := by
  cases a with
  | parsed lex p steps refine =>
    cases b with
    | parsed lex' p' steps' refine' =>
      rw [restored_root p steps refine,restored_root p' steps' refine']
      exact (unique_tokens syn lex lex' p p' steps steps').1

theorem refined_span (syn : syntactic goal = true)
    (a : RefinedText c goal args src t) (b : RefinedText c goal args src u) : t.span = u.span :=
  text_span syn a.text b.text

/-- Once any primary parse succeeds, every fully refined parse is
exactly a grammar derivation on this one augmented stream and mask.
The role check is repeated for the alternative derivation itself. -/
theorem fixed_stream (syn : syntactic goal = true)
    (lex : Lexed c goal args [] (goal == .Script || goal == .Module) [] gs src xs ms)
    (p : Parse c goal args us)
    (steps : Steps c goal args [] xs us ms (roles .other p)) :
    RefinedText c goal args src tree ↔
      ∃ q : Parse c goal args us, Steps c goal args [] xs us ms (roles .other q) ∧
        ∃ refined, FullyRefines c (root q) refined ∧ restoreSpans ms refined = tree := by
  constructor
  · intro full
    cases full with
    | parsed b q y refined =>
      obtain ⟨_,_,rfl,rfl,rfl⟩ := unique_streams syn lex b p q steps y
      exact ⟨q,y,_,refined,rfl⟩
  · rintro ⟨q,y,_,refined,rfl⟩
    exact .parsed lex q y refined

/-- A property of every refined parse, such as agreement with one
accepted tree on early errors, is reduced to syntactic and supplemental
choices on fixed tokens. No additional lexical or ASI search remains. -/
theorem agreement_iff (syn : syntactic goal = true)
    (lex : Lexed c goal args [] (goal == .Script || goal == .Module) [] gs src xs ms)
    (p : Parse c goal args us)
    (steps : Steps c goal args [] xs us ms (roles .other p)) (property : Node → Prop) :
    (∀ tree, RefinedText c goal args src tree → property tree) ↔
      ∀ q : Parse c goal args us, Steps c goal args [] xs us ms (roles .other q) →
        ∀ refined, FullyRefines c (root q) refined → property (restoreSpans ms refined) := by
  constructor
  · intro h q s refined ok
    exact h _ (.parsed lex q s ok)
  · intro h tree full
    obtain ⟨q,s,refined,ok,rfl⟩ := (fixed_stream syn lex p steps).mp full
    exact h q s refined ok

end Ecma262.Grammar.LexicalDeterminism
