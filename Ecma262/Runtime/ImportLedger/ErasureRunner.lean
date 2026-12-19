module

public import Ecma262.Runtime.ImportLedger.Erasure
public import Ecma262.Runtime.Runner.Deferred
public import Ecma262.Runtime.Runner.Modules

@[expose] public section

namespace Ecma262.Runtime.ImportLedger.Erasure
open Runner

/-- The comparison plan of the source runner is determined entirely by
the comparison record. Only the two heap-taking host decisions remain. -/
theorem runner (r : Realm) (host : Host)
    (allocate : ∀ h gs ds n shared, host.canAllocate (replace h gs ds) n shared =
      host.canAllocate h n shared)
    (code : ∀ h gs ds o, host.codeForEval (replace h gs ds) o = host.codeForEval h o) :
    Independent (dispatch r host) := by
  refine ⟨allocate,code,?_⟩
  intro policy chosen
  change some StableSort.policy = some policy at chosen
  cases chosen
  intros
  rfl

theorem isolated (r : Realm) (id : Nat) (canSuspend : Bool) :
    Independent (dispatch r (isolatedHost id canSuspend)) :=
  runner r _ (by intros; rfl) (by intros; rfl)

theorem deferred (r : Realm) (id : Nat) (canSuspend : Bool) :
    Independent (dispatch r (Deferred.host id canSuspend)) :=
  runner r _ (by intros; rfl) (by intros; rfl)

theorem modules (r hostRealm : Realm) (units : List Modules.UnitSource) :
    Independent (dispatch r (Modules.host hostRealm units)) :=
  runner r _ (by intros; rfl) (by intros; rfl)

end Ecma262.Runtime.ImportLedger.Erasure
