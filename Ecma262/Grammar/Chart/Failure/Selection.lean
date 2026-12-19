module

public import Ecma262.Grammar.Chart.Contextual.Fast
public import Ecma262.Grammar.Chart.Reject.Changed
public import Ecma262.Grammar.ParseFailure

@[expose] public section

namespace Ecma262.Grammar.Chart.Failure
open ASI StableGoal

variable {c : Config} {goal : NT} {args : List Argument} {ε : Type}
  {before : Stream} {first r t ins : Bool} {pending src chunk rest : Source}
  {find : Lookup c ε} {oracle : StableGoal.Oracle c goal args ε}
  {tests : PrefixTests c goal args ε} {syn : LexicalAudit.syntactic goal = true}

theorem same (found : Found c goal args before first src)
    (ctx : lexicalContext c goal args before first r t)
    (step : Longest c (chooseGoal first r t) src chunk rest) :
    found.chunk = chunk ∧ found.rest = rest := by
  obtain ⟨_,_,original,matchOld⟩ := found.valid
  rw [ctx.unique original] at step
  exact matchOld.unique step

/-- A negative answer on the optimized lexical path excludes all matches
in every valid context, including the contexts not computed explicitly. -/
theorem select_none (checked : StableGoal.select find oracle before first src = .ok none)
    (ctx : lexicalContext c goal args before first r t)
    (step : Longest c (chooseGoal first r t) src chunk rest) : False := by
  unfold StableGoal.select at checked
  split at checked
  · rename_i ok
    have matchOld := independent_comment ok step false false
    cases h : Chart.fastLongest find (chooseGoal first false false) src with
    | error e => simp [h,Bind.bind,Except.bind] at checked
    | ok a =>
      cases a with
      | none no => exact no _ _ matchOld
      | found => simp [h,Bind.bind,Except.bind,pure,Except.pure] at checked
  · cases h : oracle before first src with
    | error e => simp [h,Bind.bind,Except.bind] at checked
    | ok chosen =>
      cases query : Chart.fastLongest find chosen.g src with
      | error => simp [h,query,Bind.bind,Except.bind] at checked
      | ok a =>
        cases a with
        | none no => exact chosen.reject no ctx _ _ step
        | found => simp [h,query,Bind.bind,Except.bind,pure,Except.pure] at checked

/-- Whichever branch the lexical derivation used, the old input
element must be a non-trivia match before the insertion decision. -/
theorem old_exists (ctx : lexicalContext c goal args (whenInserted ins before) first r t)
    (probe : ins = true → lookaheadAtInsertion c goal args before first pending src chunk)
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (keep : ¬ trivia c src rest) :
    ∃ old : Found c goal args before first src, ¬trivia c src old.rest := by
  cases ins with
  | false => exact ⟨⟨chunk,rest,.isFalse keep,_,_,ctx,step⟩,keep⟩
  | true =>
    obtain ⟨_,_,text,tail,ct,st,ok,_⟩ := probe rfl
    exact ⟨⟨text,tail,.isFalse ok,_,_,ct,st⟩,ok⟩

theorem old_kept (old : Found c goal args before first src)
    (ctx : lexicalContext c goal args (whenInserted ins before) first r t)
    (probe : ins = true → lookaheadAtInsertion c goal args before first pending src chunk)
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (keep : ¬ trivia c src rest) : ¬ trivia c src old.rest := by
  obtain ⟨found,valid⟩ := old_exists ctx probe step keep
  obtain ⟨_,_,oldctx,oldstep⟩ := found.valid
  rw [(same old oldctx oldstep).2]
  exact valid

theorem selected (checked : StableGoal.select find oracle before first src = .ok none)
    (ctx : lexicalContext c goal args (whenInserted ins before) first r t)
    (probe : ins = true → lookaheadAtInsertion c goal args before first pending src chunk)
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (keep : ¬ trivia c src rest) : False := by
  obtain ⟨found,_⟩ := old_exists ctx probe step keep
  obtain ⟨_,_,oldctx,oldstep⟩ := found.valid
  exact select_none checked oldctx oldstep

/-- A changed token spelling implies a slash or brace boundary, so
the original probe is decided completely by the suffix-independent
rejection test. An inconclusive chart cannot supply this premise. -/
theorem changed (old : Found c goal args before first src)
    (keep : ¬ trivia c src old.rest)
    (probe : lookaheadAtInsertion c goal args before first pending src chunk)
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (diff : old.chunk ≠ chunk)
    (checked : rejectOracle syn tests before (old.token pending) = .ok none) : False := by
  obtain ⟨a,b,ctx,oldStep⟩ := old.valid
  let look : ContextSearch.Look c goal args before first src :=
    ⟨⟨(a,b),ctx⟩,old.chunk,old.rest,oldStep,keep⟩
  have impossible := (Reject.changed_iff syn tests look step diff (pending := pending) checked).mpr probe
  contradiction

theorem choose_none (old : Found c goal args before first src)
    (ok : ¬trivia c src old.rest)
    (ctx : lexicalContext c goal args (whenInserted ins before) first r t)
    (probe : ins = true → lookaheadAtInsertion c goal args before first pending src chunk)
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (keep : ¬ trivia c src rest)
    (checked : StableGoal.choose find oracle (rejectOracle syn tests) pending old ok ins = .ok none) :
    False := by
  cases ins with
  | false => cases checked
  | true =>
    rw [StableGoal.choose,StableGoal.rescan] at checked
    split at checked
    · cases checked
    cases h : StableGoal.select find oracle (whenInserted true before) first src with
    | error => simp [h,Bind.bind,Except.bind] at checked
    | ok answer =>
      cases answer with
      | none => exact select_none h ctx step
      | some fresh =>
        have eq := same fresh ctx step
        simp only [h,Bind.bind,Except.bind] at checked
        cases skip : fresh.skip with
        | isTrue yes => rw [eq.2] at yes; exact keep yes
        | isFalse nonTrivia =>
          rw [skip] at checked
          by_cases diff : old.chunk = fresh.chunk
          · simp [diff,pure,Except.pure] at checked
          · cases cert : rejectOracle syn tests before (old.token pending) with
            | error => simp [diff,cert] at checked
            | ok opt =>
              cases opt with
              | none => exact changed old ok (probe rfl) step (by rwa [← eq.1]) cert
              | some => simp [diff,cert,pure,Except.pure] at checked

end Ecma262.Grammar.Chart.Failure
