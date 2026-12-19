import Checks.Waiters
import Ecma262.Runtime.Runner.Waiters.Modules
import Ecma262.Runtime.Runner.Waiters.Timing

namespace Checks.TimerClock
open Ecma262 Ecma262.Memory.Waiters
set_option exponentiation.threshold 2200
set_option maxRecDepth 4096

def atMillis (n : Int) (ok : -8640000000000000 ≤ n ∧ n ≤ 8640000000000000 := by decide) :
    Date.Time := ⟨n,ok⟩

/-- A positive subnormal delay and a positive non-binary64 fractional
half-tick both move a clock initially at the epoch past millisecond zero. -/
theorem smallest :
    Instant.delivery 0 (.finite false 1) (some (Time.ofTicks 1)) = some (atMillis 1) ∧
    Instant.alarm 0 (some ⟨0,Checks.Waiters.quarter⟩) = some (atMillis 1) ∧
    Instant.alarm 7 (some ⟨0,Checks.Waiters.quarter⟩) = some (atMillis 7) := by decide +kernel

theorem fractional :
    let deadline := Time.ofTicks (5 * (Number.scale / 2))
    Instant.alarm 0 (some deadline) = some (atMillis 3) ∧
    ¬Deadline.due (some deadline) 2 ∧ Deadline.due (some deadline) 3 := by
  dsimp only [Deadline.due]
  decide +kernel

theorem range :
    let top := Time.ofMillis 8640000000000000
    Instant.alarm 0 (some top) = some (atMillis 8640000000000000) ∧
    Instant.alarm 0 (some {top with fraction := Checks.Waiters.quarter}) = none ∧
    Instant.alarm 0 none = none := by decide +kernel

theorem outside (t : Date.Time) (afterEpoch : 0 ≤ t.val) :
    ¬ Deadline.due (some {(Time.ofMillis 8640000000000000) with
      fraction := Checks.Waiters.quarter}) t.val :=
  Instant.missed (base := 0) range.2.1 t afterEpoch

/-- A stale job still needs its full host delay. An already reached
deadline does not allow invoking the captured closure early. -/
theorem stale :
    Instant.delivery 20 (.ofInt 8) (some (Time.ofMillis 4)) = some (atMillis 28) := by
  decide +kernel

end Checks.TimerClock
