module

public import Ecma262.Runtime.OptionalAudit.Static

@[expose] public section

namespace Ecma262.Runtime.OptionalAudit

open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {base : Value} {strict tail : Bool}
  {args : Arguments} {raw : Value} {actual : Option Value}

/-- The call after selecting a receiver. No direct-eval dispatch occurs
for `eval?.(...)`. The tail transition follows the callability check. -/
def invocation (δ : Dispatch) (fn this : Value) (args : Arguments) (tail : Bool) : Effect Operand :=
  followed (followed (run δ args) fun values =>
    followed (slot Cell.callable fn) fun callable =>
      if callable then followed (if tail then releaseFrame else success ()) fun _ =>
        dispatchCall δ fn this values
      else failure .typeError) fun result => success (.value result)

theorem bare_call (defined : base ≠ .undefined) (nonnull : base ≠ .null) :
    run δ (optionalChain r (.done (.value base)) (.call args tail) []) =
      invocation δ base .undefined args tail := by
  rw [proceed _ _ defined nonnull]
  simp only [chain,List.foldl_nil,step,receiver,followed_success,invocation]

theorem property_call (fn : Value) (key : Value ⊕ PrivateName) :
    run δ (chainEvaluation r fn (.ref ⟨.property base key actual,strict⟩) (.call args tail)) =
      invocation δ fn (actual.getD base) args tail := by
  rw [run_step,step,receiver,followed_success]
  rfl

/-- `obj.key?.(...)` and `super.key?.(...)`. Key normalization is part
of the GetValue operation. Any super receiver survives that operation. -/
theorem optional_call :
    run δ (optionalChain r (.done (property base raw actual strict)) (.call args tail) []) =
      followed (valueOf δ r (property base raw actual strict)) fun fn =>
        if fn = .undefined ∨ fn = .null then success (.value .undefined)
        else invocation δ fn (actual.getD base) args tail := by
  rw [evaluation,run_done,followed_success]
  simp only [guarded,chain,List.foldl_nil,step,property,receiver,followed_success,invocation]

/-- `obj?.key(...)` does not guard the value of `key`. Even for a null or
undefined method the argument list is evaluated before a TypeError. -/
theorem continued_call (name : JSString) (defined : base ≠ .undefined) (nonnull : base ≠ .null) :
    run δ (optionalChain r (.done (.value base)) (.named name strict) [.call args tail]) =
      followed (valueOf δ r (property base (.string name) none strict)) fun fn =>
        invocation δ fn base args tail := by
  rw [proceed _ _ defined nonnull]
  simp only [chain,List.foldl_cons,List.foldl_nil,extend,step,followed_success,property,receiver,
    Option.getD_none,invocation]

/-- A second `?.` introduces a new guard. If `obj` is not nullish,
`obj?.key?.(...)` and `obj.key?.(...)` have exactly the same effects. -/
theorem another_guard (name : JSString) (defined : base ≠ .undefined) (nonnull : base ≠ .null)
    (suffix : ChainStep) (rest : List ChainStep) :
    run δ (optionalChain r (optionalChain r (.done (.value base)) (.named name strict) [])
        suffix rest) =
      run δ (optionalChain r (.done (property base (.string name) none strict)) suffix rest) := by
  rw [evaluation,proceed _ _ defined nonnull,evaluation,run_done]
  rfl

theorem skip_both (nullish : base = .undefined ∨ base = .null)
    (first next : ChainStep) (rest more : List ChainStep) :
    run δ (optionalChain r (optionalChain r (.done (.value base)) first rest) next more) =
      success (.value .undefined) := by
  rw [evaluation,value_base,guarded,ite_eq_left nullish,followed_success,
    valueOf,ReferenceRecords.get,followed_success,followed_success,guarded]
  exact ite_eq_left (Or.inl rfl)

/-- On non-callable primitive values, the only possible failure after a
normal argument list is TypeError, regardless of the tail flag. -/
theorem rejected {fn this : Value} (primitive : ∀ o, fn ≠ .object o) :
    invocation δ fn this args tail h final out ↔
      (∃ values, Runs δ h args final (.ok values) ∧ out = .error (.fault .typeError)) ∨
      (∃ err, Runs δ h args final (.error err) ∧ out = .error err) := by
  have never : slot Cell.callable fn = success false := by
    cases fn <;> first | rfl | exact (primitive _ rfl).elim
  simp only [invocation,never,followed_success,Bool.false_eq_true,ite_false]
  simp [followed,success,ReferenceRecords.failure,run]
  grind

end Ecma262.Runtime.OptionalAudit
