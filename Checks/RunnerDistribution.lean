import Ecma262.Runtime.Runner.Random.Distribution
import Ecma262.Runtime.MathAudit

namespace Checks.RunnerDistribution
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Runner.Random
open Ecma262.Runtime.Runner.Random.Distribution

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2200

private theorem occurrences (src : Math.RandomStreams Nat) (r start n : Nat) (p : Number → Bool) :
    (MathAudit.samples src r start n).countP p =
      (List.finRange n).countP (fun i => p (src.stream r (i.val + start))) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [MathAudit.samples,List.finRange_succ,List.countP_cons,List.countP_cons,List.countP_map,ih]
    simp only [Fin.val_zero,Nat.zero_add,Function.comp_def,Fin.val_succ,
      Nat.add_assoc,Nat.add_comm 1 start]

/-- Fetch the installed function once, then call it for the whole block
with arbitrary receivers and arguments. The resulting sequence is
attainable and unique, and the only heap change is to the realm's
random counter. Every interval bound concerns that same sequence. -/
theorem calls {h : Heap} {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {seed k : Nat}
    (installed : MathAudit.Installed r h) (chosen : host.random = some (streams seed))
    (start : h.randomCounts r.identity = 2^52*k)
    (events : List (Value × List Value)) (size : events.length = 2^52) :
    let δ := ecmaDispatch caller opts host policy
    ∃ fn values, Runs δ h (get r.mathObject (key "random")) h (.ok (.object fn)) ∧
      (∀ last result, MathAudit.Calls δ fn h events last result ↔
        last = MathAudit.advance h r.identity (2^52) ∧ result = values) ∧
      ∀ a b d : Nat, 0 < d → a ≤ b → b ≤ d →
        let hits := values.countP (inside a b d)
        hits = cut b d - cut a d ∧ hits * d < (b-a) * 2^52 + d ∧ (b-a) * 2^52 < hits * d + d := by
  intro δ
  obtain ⟨fn,look,link⟩ := installed.random (initial := caller) (opts := opts)
    (host := host) (policy := policy)
  refine ⟨fn,MathAudit.samples (streams seed) r.identity (2^52*k) (2^52),look,?_,?_⟩
  · intro last result
    rw [link.calls_iff chosen events,size,start]
  · intro a b d pos order bound
    dsimp only
    rw [occurrences]
    exact ⟨count_eq seed r.identity k pos order bound,
      discrepancy seed r.identity k pos order bound⟩

/-- Neither endpoint of [1/3,2/3) is representable as a binary64
number. The exact count rounds down by one third of an observation. -/
theorem middle_third (s r k : Nat) : count s r k 1 2 3 = 1501199875790165 := by
  rw [count_eq s r k (by decide) (by decide) (by decide)]
  decide

theorem top_cell (s r k : Nat) :
    count s r k (2^52-1) (2^52) (2^52) = 1 := by
  rw [aligned s r k (by decide) (by decide)]

end Checks.RunnerDistribution
