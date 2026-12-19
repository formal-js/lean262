module

public import Ecma262.Grammar.Chart.Reject
public import Ecma262.Grammar.Chart.StableGoal

@[expose] public section

namespace Ecma262.Grammar.Chart.Reject
open ASI LexicalAudit ContextSearch

variable {c : Config} {goal : NT} {args : List Argument} {ε : Type}
  {before : Stream} {first r t : Bool} {pending src chunk rest : Source}

/-- All changes of spelling between the old and new lexical goals fall
inside the boundary class. A successful query therefore decides exactly
the independent lookahead obligation at the insertion site. -/
theorem changed_iff (syn : syntactic goal = true) (tests : PrefixTests c goal args ε)
    (look : ContextSearch.Look c goal args before first src)
    (next : Longest c (chooseGoal first r t) src chunk rest)
    (changed : look.chunk ≠ chunk)
    {answer : Option (PLift (∀ suffix, ¬ allowed c goal args before (look.token pending) suffix))}
    (checked : rejectOracle syn tests before (look.token pending) = .ok answer) :
    answer.isSome = true ↔ lookaheadAtInsertion c goal args before first pending src chunk :=
  supported_iff syn tests look changed (StableGoal.changed look.step next changed) checked

/-- A successful rescan determines whether *any* valid post-insertion
match exists, including the cases where the goals or the spellings are
identical. Search exhaustion has no such meaning. -/
theorem rescan_iff (syn : syntactic goal = true) (tests : PrefixTests c goal args ε)
    (lookup : Lookup c ε) (oracle : ContextOracle c goal args ε)
    (look : ContextSearch.Look c goal args before first src)
    (checked : rescan lookup oracle (rejectOracle syn tests) pending look = .ok answer) :
    answer.isSome = true ↔ Nonempty (Next c goal args before first pending src true) := by
  constructor
  · intro some
    obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp some
    exact ⟨a⟩
  rintro ⟨w⟩
  unfold rescan at checked
  cases selection : oracle (whenInserted true before) first with
  | error e => simp [selection,Bind.bind,Except.bind] at checked
  | ok ctx =>
    have witness := w.read.step
    rw [lexicalContext.unique w.read.ctx.property ctx.property] at witness
    simp only [selection,Bind.bind,Except.bind] at checked
    split at checked
    · cases checked; rfl
    next diff =>
      cases picked : longest lookup (chooseGoal first ctx.val.1 ctx.val.2) src with
      | error e => simp [picked] at checked
      | ok a =>
        rw [picked] at checked
        cases a with
        | none no => exact False.elim (no _ _ witness)
        | found x y step skip =>
          obtain ⟨rfl,rfl⟩ := witness.unique step
          cases skip with
          | isTrue skip => exact False.elim (w.read.keep skip)
          | isFalse keep =>
            by_cases same : look.chunk = w.read.chunk
            · simp [same] at checked
              cases checked; rfl
            · cases asked : rejectOracle syn tests before (look.token pending) with
              | error e => simp [same,asked] at checked
              | ok opt =>
                have hit := (changed_iff syn tests look witness same asked).mpr (w.probe rfl)
                obtain ⟨cert,rfl⟩ := Option.isSome_iff_exists.mp hit
                simp [same,asked] at checked
                cases checked; rfl

end Ecma262.Grammar.Chart.Reject
