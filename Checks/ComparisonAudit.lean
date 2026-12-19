import Ecma262.Runtime.ComparisonAudit.Consequences

namespace Checks.ComparisonAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ComparisonAudit ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h f : Heap} {v : Value} {err : Abrupt}

example {outer : PrivateEnv} {first second : PrivateName} (same : first.description = second.description)
    (different : first.id ≠ second.id) :
    let nested := PrivateEnv.scope (.scope outer [first]) [second]
    Resolves first.description second nested ∧ ¬Resolves first.description first nested := by
  intro nested
  have here : Resolves first.description second nested :=
    .here (before := []) same.symm (by simp)
  refine ⟨here,fun other => different ?_⟩
  exact congrArg PrivateName.id (Option.some.inj
    ((resolves_iff.mpr other).symm.trans (resolves_iff.mpr here)))

/-- A primitive right operand fails before an object on the left could
run its @@toPrimitive hook. -/
example (key : ObjectId) :
    action δ r (.object key) .member .null = ReferenceRecords.failure .typeError :=
  primitive_target _ _ _ _ (by intro obj h; cases h)

example (id : JSString) (expr : Evaluation)
    (rhs : Runs δ h expr f (.error err)) :
    Runs δ h (privateIn r id expr) f (.error err) := by
  change run δ _ _ _ _
  rw [run_private,followed_error]
  exact .inl (followed_error.mpr (.inl rhs))

/-- Unordered is false under both polarities. -/
example (want : Bool) : verdict want none = success false := rfl

example (x y : Value) :
    action δ r x .strict y = success (x.isStrictlyEqual y) := by
  rw [(equality_helpers δ r x y).2.2.1]; rfl

example (target : ObjectId) (abrupt : method δ target .getProto h f (.error err)) :
    Runs δ h (prototypeContains target target) f (.error err) := by
  change run δ _ _ _ _
  rw [run_chain]
  exact .abrupt abrupt

end Checks.ComparisonAudit
