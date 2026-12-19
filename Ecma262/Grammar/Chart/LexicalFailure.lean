module

public import Ecma262.Grammar.Chart.Failure

@[expose] public section

namespace Ecma262.Grammar.Chart.LexicalFailure
open ASI StableGoal
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {c : Config} {goal : NT} {args : List Argument} {src chunk rest : Source}
    {first r t : Bool} {before : Stream}

/-- No possible lexical history up to the current position admits a
scan of this suffix. Earlier tokens may differ by virtual semicolons. -/
def Dead (c : Config) (goal : NT) (args : List Argument) (first : Bool) (src : Source) :=
  ∀ before pending gs ts mask, TemplateContext.clean before = true →
    ¬ Lexed c goal args before first pending gs src ts mask

def fixed (c : Config) (goal : NT) (first : Bool) (src : Source) :=
  first || stable src || (TriviaAudit.fastTrivia c (chooseGoal first false false) src).isSome ||
    (src.head? == some 125 && TemplateContext.exteriorNT goal)

/-- Before any backtick token, the goal can exclude a template
continuation even when insertion changes the admissible productions. -/
theorem force (same : fixed c goal first src)
    (ok : TemplateContext.clean before)
    (ctx : lexicalContext c goal args before first r t)
    (matchHere : Longest c (chooseGoal first r t) src chunk rest) :
    Longest c (chooseGoal first false false) src chunk rest := by
  rcases Bool.or_eq_true_iff.mp same with ordinary|brace
  · exact independent_comment ordinary matchHere false false
  obtain ⟨head,exterior⟩ := Bool.and_eq_true_iff.mp brace
  have no := TemplateContext.no_continuation (c := c) (args := args) exterior ok
  rcases ctx with init|⟨_,templ⟩
  · subst first; exact matchHere
  apply (agree (r' := false) (t' := false) _ _).mp matchHere
  · intro slash
    rw [slash] at head
    contradiction
  · exact fun _ => Bool.eq_false_iff.mpr (fun yes => no (templ.mp yes))

theorem inserted (ok : TemplateContext.clean before) (i : Bool) :
    TemplateContext.clean (whenInserted i before) := by
  cases i
  · exact ok
  · change TemplateContext.clean (before ++ [semi]) = true
    unfold TemplateContext.clean at *
    rw [List.all_append,ok]
    rfl

theorem emitted (ok : TemplateContext.clean before)
    (safe : chunk.head? != some 96) (i : Bool) (pending : Source) :
    TemplateContext.clean (before ++ emitTokens i ⟨chunk,containsLT pending,pending⟩) := by
  unfold TemplateContext.clean at *
  rw [List.all_append,ok]
  have semiOK : (semi.text.head? != some 96) = true := rfl
  cases i <;> simpa only [emitTokens,↓reduceIte,Bool.false_eq_true,List.all_cons,List.all_nil,
    Bool.and_true,Bool.true_and,semiOK] using safe

theorem stop (ne : src ≠ []) (same : fixed c goal first src)
    (no : ∀ a b, ¬ Longest c (chooseGoal first false false) src a b) :
    Dead c goal args first src := by
  intro before pending gs ts mask clean scan
  cases scan with
  | eof => exact ne rfl
  | discard ctx step _ _ => exact no _ _ (force same clean ctx step)
  | emit ctx _ step _ _ => exact no _ _ (force same (inserted clean _) ctx step)

theorem earlier (same : fixed c goal first src)
    (step : Longest c (chooseGoal first false false) src chunk rest)
    (safe : chunk.head? != some 96) (dead : Dead c goal args false rest) :
    Dead c goal args first src := by
  intro before pending gs ts mask clean scan
  cases scan with
  | eof =>
    have := step.parts
    exact step.nonempty (List.append_eq_nil_iff.mp this.symm).1
  | discard ctx other _ sub =>
    obtain ⟨_,rfl⟩ := step.unique (force same clean ctx other)
    exact dead _ _ _ _ _ clean sub
  | emit ctx _ other _ sub =>
    obtain ⟨rfl,rfl⟩ := step.unique (force same (inserted clean _) ctx other)
    exact dead _ _ _ _ _ (emitted clean safe _ _) sub

/-- Stops at an ambiguous slash or a possible template head. In every
inconclusive case the ordinary grammar search still runs. -/
def scan (find : Lookup c ε) (goal : NT) (args : List Argument) :
    Nat → (first : Bool) → (src : Source) → Option (PLift (Dead c goal args first src))
  | 0, _, _ => none
  | n+1, first, src => do
    if ne : src = [] then none
    else if same : fixed c goal first src then
      match fastLongest find (chooseGoal first false false) src with
      | .error _ => none
      | .ok (.none no) => some ⟨stop ne same no⟩
      | .ok (.found chunk rest step _) =>
        if clean : chunk.head? != some 96 then
          let tail ← scan find goal args n false rest
          return ⟨earlier same step clean tail.down⟩
        else none
    else none

def reject (c : Config) (goal : NT) (args : List Argument)
    (src : Source) (fuel : Nat) : Option (PLift (ParseFailure c goal args src)) := do
  let dead ← scan (lookup c fuel) goal args src.length (goal == .Script || goal == .Module) src
  return ⟨by
    apply ParseFailure.iff_no_tree.mpr
    rintro ⟨_,⟨⟨lex,_,_,_⟩⟩⟩
    exact dead.down _ _ _ _ _ rfl lex⟩

end Ecma262.Grammar.Chart.LexicalFailure
