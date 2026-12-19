import Ecma262.Runtime.OperatorsAudit

namespace Checks.OperatorsAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.OperatorsAudit

set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {obj fn : ObjectId}
  {s : SymbolId} {err : Abrupt} {k : JSString}

/-- Even with a Symbol on the left, the right operand is evaluated
before the first numeric conversion can throw. -/
theorem right_first {rhs : Evaluation} (stop : Runs δ h rhs final (.error err)) (op : BinaryOp) :
    Runs δ h (binaryExpression r (.done (.value (.symbol s))) op rhs) final (.error err) :=
  binary_error.mpr (.inr ⟨h,_,.done,.inr ⟨h,.symbol s,.inl ⟨h,_,⟨rfl,rfl⟩,rfl,rfl⟩,.inl stop⟩⟩)

/-- Addition must attempt the right @@toPrimitive lookup in this case.
Subtraction already failed to convert the left Symbol. -/
theorem addition_distinction
    (access : Executes δ h (.invoke obj (.get (.sym r.options.toPrimitiveSymbol) (.object obj)))
      final (.error err)) :
    Runs δ h (binaryResult r (.symbol s) .add (.object obj)) final (.error err) ∧
    binaryResult r (.symbol s) .sub (.object obj) = .raise .typeError :=
  ⟨.step access .done,rfl⟩

theorem default_hint {cell : Cell} {right : Value}
    (access : Executes δ h (.invoke obj (.get (.sym r.options.toPrimitiveSymbol) (.object obj)))
      mid (.ok (.object fn)))
    (existsCell : mid.objects fn = some {cell with callable := true})
    (stop : Executes δ mid (.invoke fn (.call (.object obj) [.string Hint.default.text]))
      final (.error err)) :
    Runs δ h (binaryResult r (.object obj) .add right) final (.error err) :=
  .step access (.step (.read existsCell) (.step stop .done))

theorem number_hint {cell : Cell} {right : Value}
    (access : Executes δ h (.invoke obj (.get (.sym r.options.toPrimitiveSymbol) (.object obj)))
      mid (.ok (.object fn)))
    (existsCell : mid.objects fn = some {cell with callable := true})
    (stop : Executes δ mid (.invoke fn (.call (.object obj) [.string Hint.number.text]))
      final (.error err)) :
    Runs δ h (binaryResult r (.object obj) .shl right) final (.error err) :=
  .step access (.step (.read existsCell) (.step stop .done))

theorem unary_bigint (r : Realm) (z : Int) :
    unary r .plus (.done (.value (.bigint z))) = .raise .typeError ∧
    unary r .minus (.done (.value (.bigint z))) = .done (.bigint (-z)) ∧
    unary r .complement (.done (.value (.bigint z))) = .done (.bigint (-z-1)) :=
  ⟨rfl,rfl,rfl⟩

theorem signed_counts (r : Realm) :
    binaryResult r (.bigint (-5)) .shl (.bigint (-1)) = .done (.bigint (-3)) ∧
    binaryResult r (.bigint (-5)) .div (.bigint 2) = .done (.bigint (-2)) ∧
    binaryResult r (.bigint (-5)) .rem (.bigint 2) = .done (.bigint (-1)) ∧
    binaryResult r (.bigint 1) .shr (.bigint (-33)) = .done (.bigint 8589934592) ∧
    binaryResult r (.bigint 0) .ushr (.bigint 0) = .raise .typeError ∧
    binaryResult r (.bigint 0) .pow (.bigint (-1)) = .raise .rangeError ∧
    binaryResult r (.number .one) .div (.bigint 0) = .raise .typeError :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem shifted :
    (Number.ofInt (-1)).signedRightShift (Number.ofInt 33) = Number.ofInt (-1) ∧
    (Number.ofInt (-1)).unsignedRightShift (Number.ofInt 33) = Number.ofInt 2147483647 ∧
    Number.one.leftShift (Number.ofInt (-1)) = Number.ofInt (-2147483648) := by decide +kernel

private def target (obj : ObjectId) (k : JSString) : Evaluation :=
  .done (ReferenceRecords.property (.object obj) (.string k) none true)

theorem coerced_postfix
    (access : Executes δ h (.invoke obj (.get (.str k) (.object obj))) mid (.ok (.boolean true)))
    (write : Executes δ mid (.invoke obj (.set (.str k) (ReferenceRecords.changed true (.number .one))
      (.object obj))) final (.ok true)) :
    Runs δ h (update r (target obj k) false true true) final (.ok (.number .one)) := by
  refine update_normal.mpr ⟨.number .one,?_,rfl⟩
  refine ⟨h,ReferenceRecords.property (.object obj) (.string k) none true,mid,.boolean true,
    ReferenceRecords.property (.object obj) (.string k) none true,mid,.done,?_,⟨rfl,rfl⟩,?_⟩
  · rw [← ReferenceRecords.run_get]
    exact .step access .done
  · rw [← ReferenceRecords.run_put]
    exact .step write .done

theorem rejected_write
    (access : Executes δ h (.invoke obj (.get (.str k) (.object obj))) mid (.ok (.bigint 0)))
    (write : Executes δ mid (.invoke obj (.set (.str k) (.bigint (-1)) (.object obj)))
      final (.ok false)) (post : Bool) :
    Runs δ h (update r (target obj k) false false post) final (.error (.fault .typeError)) :=
  .step access (.step write .done)

theorem thrown_after_write
    (access : Executes δ h (.invoke obj (.get (.str k) (.object obj))) mid (.ok (.bigint 0)))
    (write : Executes δ mid (.invoke obj (.set (.str k) (.bigint (-1)) (.object obj)))
      final (.error err)) (post : Bool) :
    Runs δ h (update r (target obj k) false false post) final (.error err) :=
  .step access (.step write .done)

theorem oversized_delete (r : Realm) (c : Grammar.Config) (e : IR.Code) (n : OversizedName) :
    Syntax.production r {c with strict := true} false .UnaryExpression
      [.word (unaryText .delete),.expression (IR.Expr.mk e .invalid none (some n) false false false)] =
      .error .syntaxError := rfl

theorem invalid_update (r : Realm) (c : Grammar.Config) (e : IR.Code) (inc post : Bool) :
    Syntax.production r c false .UpdateExpression (updateParts {code := e} inc post) =
      .error .syntaxError := by cases inc <;> cases post <;> rfl

theorem web_update (δ : Dispatch) (r : Realm) (c : Grammar.Config) (e : IR.Code)
    (inc post : Bool) :
    Translates δ r (Syntax.production r c true .UpdateExpression
      (updateParts {code := e,target := .webCompat} inc post))
      (writeBack δ r (e.denote r) true inc post) :=
  update_production δ r c true false {code := e,target := .webCompat} inc post

end Checks.OperatorsAudit
