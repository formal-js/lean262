import Ecma262.Runtime.Errors
import Ecma262.Runtime.IteratorLazy

namespace Checks.IteratorLazy
open Ecma262 Ecma262.Runtime
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h₃ h₄ h₅ h₆ h₇ : Heap}
  {obj fn inner outer result result' : ObjectId}

theorem integral_sizes :
    LazyFn.size (.number .one) = .done 1 ∧
    LazyFn.size (.number .negZero) = .raise .rangeError ∧
    LazyFn.size (.bigint 1) = .raise .typeError ∧
    LazyFn.size (.number (.inf false)) = .raise .typeError := ⟨rfl,rfl,rfl,rfl⟩

theorem window_options :
    LazyFn.allowPartial .undefined = .done false ∧
    LazyFn.allowPartial (.string (lit "only-full")) = .done false ∧
    LazyFn.allowPartial (.string (lit "allow-partial")) = .done true ∧
    LazyFn.allowPartial .null = .raise .typeError := ⟨rfl,rfl,rfl,rfl⟩

theorem infinite_limits :
    LazyFn.limit r (.number (.inf false)) = .done (.inf false) ∧
    LazyFn.limit r (.number (.inf true)) = .raise .rangeError ∧
    LazyFn.limit r (.number .nan) = .raise .rangeError := ⟨rfl,rfl,rfl⟩

theorem fraction_truncated_before_sign :
    LazyFn.limit r (.number (.finite true ⟨1022 * 2^52, by decide⟩)) = .done .zero := by
  let n := Number.finite true ⟨1022 * 2^52, by decide⟩
  have lt : (Number.ofInt (2^53 - 1)).lessThan n = some false := by decide +revert
  have int : n.intForBits = 0 := by decide +revert
  change LazyFn.limit r (.number n) = _
  simp only [LazyFn.limit,show interpret (toNumber r.options (.number n)) = .done n by rfl,
    show interpret (toIntegerOrInfinity r.options (.number n)) =
      .done (.finite n.intForBits) by rfl,bind,Program.done,Program.bind,lt,int]
  rfl

theorem counter_saturates :
    LazyFn.resumeCounter (some (Number.ofInt (2^53))) = Number.ofInt (2^53) := by decide

theorem slide_when_full (a : Value) (tail : List Value) (v : Value) :
    LazyFn.slide (tail.length+1) (a :: tail) v = tail ++ [v] := by simp [LazyFn.slide]

theorem final_partial :
    LazyState.lastPartial.openIterators = [] ∧ lazyStep r .lastPartial = .done none :=
  ⟨rfl,rfl⟩

theorem resume_close_order (src active : IteratorRecord) (mapper : Value) (k : Number) :
    (LazyState.flatMap src mapper k (some active)).openIterators.reverse = [active,src] := rfl

theorem concat_captures_methods (method : ObjectId)
    (lookup : Executes δ h (.invoke obj (.get (.sym r.iteratorSymbol) (.object obj))) h₁
      (.ok (.object method)))
    (callable : h₁.objects method = some {base := Ordinary.create none, callable := true}) :
    Runs δ h (LazyFn.prepare r .concat .null [.object obj]) h₁
      (.ok (.concat [⟨method,obj⟩] none)) := by
  refine .step lookup ?_
  exact .step (.read callable) .done

theorem concat_empty (dispatch : Dispatch) (heap : Heap) :
    Runs dispatch heap (lazyStep r (.concat [] none)) heap (.ok none) :=
  .loop (.stop .done) .done

/-- On invalid size the RangeError is allocated before getting return.
Failure of that getter does not replace the original error object. -/
theorem close_before_next (failure : Abrupt) {error : ObjectId}
    (fresh : h.objects error = none)
    (lookup : Executes δ (h.set error (errorCell (r.errorProto (.native .rangeError))))
      (.invoke obj (.get (key "return") (.object obj))) h₁
      (.error failure)) :
    Runs δ h (iteratorLazy r .chunks (.object obj) [.number .zero]) h₁
      (.error (.thrown (.object error))) := by
  exact .step (.alloc fresh) (.step lookup .done)

theorem next_get_failure_not_closed (failure : Abrupt)
    (lookup : Executes δ h (.invoke obj (.get (key "next") (.object obj))) h₁
      (.error failure)) :
    Runs δ h (iteratorLazy r .windows (.object obj) [.number .one]) h₁ (.error failure) := by
  exact .step lookup .done

theorem take_zero_propagates_close (next : Value) (failure : Abrupt)
    (lookup : Executes δ h (.invoke obj (.get (key "return") (.object obj))) h₁
      (.error failure)) :
    Runs δ h (lazyStep r (.take ⟨obj,next,false⟩ .zero)) h₁ (.error failure) := by
  exact .step lookup .done

/-- The rejected inner step closes the outer iterator alone. -/
theorem failed_inner (mapper next : Value) (counter : Number) {error : ObjectId}
    (fresh : h.objects error = none)
    (closeOuter : Executes δ (h.set error (errorCell (r.errorProto (.native .typeError))))
      (.invoke outer (.get (key "return") (.object outer))) h₁
      (.ok .undefined)) :
    Runs δ h (lazyStep r (.flatMap ⟨outer,next,false⟩ mapper counter
      (some ⟨inner,.undefined,false⟩))) h₁ (.error (.thrown (.object error))) := by
  refine .loop (.abrupt ?_) .done
  exact .step (.alloc fresh) (.step closeOuter .done)

def callableCell : Cell := {base := Ordinary.create none, callable := true}

/-- A one-element skip reads the done property but not the value. The
second result's value is then yielded with the skip count exhausted. -/
theorem drop_skips_value
    (firstCallable : h.objects fn = some callableCell)
    (first : Executes δ h (.invoke fn (.call (.object obj) [])) h₁ (.ok (.object result)))
    (firstDone : Executes δ h₁ (.invoke result (.get (key "done") (.object result))) h₂
      (.ok (.boolean false)))
    (secondCallable : h₂.objects fn = some callableCell)
    (second : Executes δ h₂ (.invoke fn (.call (.object obj) [])) h₃ (.ok (.object result')))
    (secondDone : Executes δ h₃ (.invoke result' (.get (key "done") (.object result'))) h₄
      (.ok (.boolean false)))
    (v : Value) (readValue : Executes δ h₄ (.invoke result' (.get (key "value") (.object result')))
      h₅ (.ok v)) :
    let it : IteratorRecord := ⟨obj,.object fn,false⟩
    Runs δ h (lazyStep r (.drop it .one)) h₅ (.ok (some (v,.drop it .zero))) := by
  intro it
  refine .loop (.more (next := Number.zero) (h' := h₂) ?_ (.stop ?_)) .done
  · refine .step (.read firstCallable) (.step first (.step firstDone ?_))
    rw [← show Number.one.subtract .one = .zero by decide]
    exact .done
  · exact .step (.read secondCallable) (.step second (.step secondDone (.step readValue .done)))

section
variable (p : h.objects fn = some callableCell)
  (endStep : Executes δ h (.invoke fn (.call (.object obj) [])) h₁ (.ok (.object result)))
  (done : Executes δ h₁ (.invoke result (.get (key "done") (.object result))) h₂
    (.ok (.boolean true)))
include p endStep done

/-- Even with allow-partial, a previous full window is not emitted again. -/
theorem no_trailing_window (a b : Value) :
    Runs δ h (lazyStep r (.windows ⟨obj,.object fn,false⟩ 2 true [a,b])) h₂ (.ok none) := by
  refine .loop (.stop ?_) .done
  exact .step (.read p) (.step endStep (.step done .done))

theorem short_window (a : Value) (arr : ObjectId)
    (make : Runs δ h₂ (createArrayFromList r [a]) h₃ (.ok arr)) :
    Runs δ h (lazyStep r (.windows ⟨obj,.object fn,false⟩ 2 true [a])) h₃
      (.ok (some (.object arr,.lastPartial))) := by
  refine .loop (.stop ?_) .done
  refine .step (.read p) (.step endStep (.step done ?_))
  have yieldOne : Runs δ h₂ (LazyFn.yieldList r [a] .lastPartial) h₃
      (.ok (some (.object arr,.lastPartial))) := by
    unfold LazyFn.yieldList
    apply Runs.bind_normal make
    exact .done
  exact Runs.bind_normal (k := fun v => Program.done (Sum.inr v : List Value ⊕ LazyFn.Yield))
    yieldOne .done
end

end Checks.IteratorLazy
