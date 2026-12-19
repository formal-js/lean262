import Ecma262.Runtime.Runner.Random
import Ecma262.Runtime.MathAudit

namespace Checks.RunnerRandom
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Runner Ecma262.Runtime.Runner.Random

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2200

/-- Actual public lookup and call with a host that supplies the generator.
At a specified counter value the result lies at a particular binary64
grid point exactly when that counter offset is the inverse image. -/
theorem position {h : Heap} {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} (installed : MathAudit.Installed r h)
    (chosen : host.random = some (streams seed)) (receiver : Value) (args : List Value)
    (k : Nat) (i y : Word) (atCounter : h.randomCounts r.identity = i.val + 2^52*k) :
    Runs (ecmaDispatch caller opts host policy) h
      (Program.bind (get r.mathObject (key "random")) (fun f => call f receiver args))
      (MathAudit.sampled h r.identity) (.ok (.number (unit y))) ↔
      i = locate seed r.identity k y := by
  rw [installed.random_iff,chosen,atCounter,← uniform]
  constructor
  · rintro ⟨_,eq,_,same⟩
    cases eq
    exact (Value.number.inj (Except.ok.inj same)).symm
  · intro eq
    exact ⟨_,rfl,rfl,congrArg (fun x => Except.ok (Value.number x)) eq.symm⟩

theorem lower : unit 0 = Number.zero := by decide
theorem upper : unit 0xfffffffffffff = .finite false 0x3feffffffffffffe := by decide

theorem first_three :
    testSource.stream 0 0 = .finite false 4604121846262804438 ∧
    testSource.stream 0 1 = .finite false 4603004323101380616 ∧
    testSource.stream 0 2 = .finite false 4598244217157140104 := by decide

end Checks.RunnerRandom
