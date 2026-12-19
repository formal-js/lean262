module

public import Ecma262.Memory.Waiters.Choose.Unique

@[expose] public section

namespace Ecma262.Memory.Waiters

/-- Select one actual cluster transition with no intervening actions.
This checks Step alone. For a protocol invocation use decProtocol as
well, in particular to exclude raw RemoveWaiter and out-of-range UTC. -/
def choose (a : Agent) (i : Nat) (canBlock : Bool) (s : State) (op : Op α) :
    Except ChooseFailure (Chosen a i canBlock s op) :=
  match Choose.attempt a i canBlock s op with
  | .ok choice => .ok choice
  | .error (.rejected reason _) => .error (.rejected reason)
  | .error (.fractionEquality _) => .error .fractionEquality

variable {a : Agent} {i : Nat} {canBlock : Bool} {s : State} {op : Op α}

/-- A rejected precondition excludes all transitions, including those
which would select a different pending job. -/
theorem choose_rejected (failed : choose a i canBlock s op = .error (.rejected reason)) :
    ¬Step a i canBlock s op next out emit := by
  intro step
  unfold choose at failed
  split at failed <;> cases failed
  rename_i blocked _
  exact blocked (Choose.necessary step)

/-- A real-comparison diagnostic can only arise from a nonzero
fraction in the operation's own deadline. -/
theorem choose_fraction (failed : choose a i canBlock s op = .error .fractionEquality) :
    ¬Choose.covered op := by
  unfold choose at failed
  split at failed <;> cases failed
  assumption

theorem choose_complete (covered : Choose.covered op)
    (step : Step a i canBlock s op next out emit) :
    ∃ choice, choose a i canBlock s op = .ok choice := by
  cases answer : choose a i canBlock s op with
  | ok choice => exact ⟨choice,rfl⟩
  | error reason =>
    cases reason with
    | rejected => exact False.elim (choose_rejected answer step)
    | fractionEquality => exact False.elim (choose_fraction answer covered)

/-- In particular every operation whose supplied record uses an
integral count of half-ticks or +∞ is fully decided on arbitrary states. -/
theorem choose_iff (covered : Choose.covered op) :
    (∃ choice, choose a i canBlock s op = .ok choice) ↔
      ∃ next out emit, Step a i canBlock s op next out emit := by
  constructor
  · rintro ⟨choice,_⟩
    exact ⟨choice.next,choice.out,choice.emit,choice.step⟩
  · rintro ⟨_,_,_,step⟩
    exact choose_complete covered step

/-- Exact replay of every covered non-dequeue Step. No assumptions
about other agents or intervening schedule choices are needed. -/
theorem choose_exact (covered : Choose.covered op) (fixed : Choose.fixed op)
    (step : Step a i canBlock s op next out emit) :
    ∃ choice, choose a i canBlock s op = .ok choice ∧
      choice.next = next ∧ choice.out = out ∧ choice.emit = emit := by
  obtain ⟨choice,chosen⟩ := choose_complete covered step
  exact ⟨choice,chosen,choice.step.unique step fixed⟩

end Ecma262.Memory.Waiters
