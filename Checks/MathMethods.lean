import Ecma262.Runtime.MathMethods

namespace Checks.MathMethods
open Ecma262 Ecma262.Runtime

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

theorem distinct_names :
    ((mathConstants.map Prod.fst) ++ (mathMethods.map Prod.fst) ++ [lit "random"]).Nodup := by
  decide +kernel

theorem all_methods (op : MathMethod) :
    op ∈ mathMethods.map (fun entry => entry.2.2) := by
  cases op with
  | unary fn => cases fn <;> decide +kernel
  | _ => decide +kernel

theorem no_aliases : (mathMethods.map (fun entry => entry.2.2)).Nodup := by
  decide +kernel

theorem bindings_count : mathConstants.length = 8 ∧ mathMethods.length + 1 = 37 := by
  decide +kernel

theorem non_number_argument (r : Realm) (op : Math.Unary) (symbolId : SymbolId) :
    mathMethod r (.unary op) [.symbol symbolId] = .raise .typeError := rfl

theorem unary_nan (r : Realm) (op : Math.Unary) :
    mathMethod r (.unary op) [] = .done (.number .nan) := by
  have h : (MathInput.unary op .nan).decision = .exact .nan := Math.nan_propagates op
  change Program.done (Value.number (r.mathPolicy.resolve (.unary op .nan))) = _
  rw [MathPolicy.resolve_exact _ _ h]

theorem signed_zeros (r : Realm) :
    mathMethod r .max [.number Number.negZero,.number Number.zero] = .done (.number Number.zero) ∧
    mathMethod r .min [.number Number.zero,.number Number.negZero] = .done (.number Number.negZero) :=
  ⟨rfl,rfl⟩

theorem variadic_identity (r : Realm) :
    mathMethod r .hypot [] = .done (.number Number.zero) ∧
    mathMethod r .max [] = .done (.number (.inf true)) ∧
    mathMethod r .min [] = .done (.number (.inf false)) := ⟨rfl,rfl,rfl⟩

theorem coerce_every_argument (r : Realm) (id : SymbolId) :
    mathMethod r .hypot [.number (.inf true),.symbol id] = .raise .typeError ∧
    mathMethod r .max [.number .nan,.symbol id] = .raise .typeError ∧
    mathMethod r .min [.number .nan,.symbol id] = .raise .typeError ∧
    mathMethod r .atan2 [.number .nan,.symbol id] = .raise .typeError ∧
    mathMethod r .pow [.number .nan,.symbol id] = .raise .typeError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem hypot_infinity_before_nan (r : Realm) :
    mathMethod r .hypot [.number .nan,.number (.inf true)] = .done (.number (.inf false)) := rfl

theorem power_branch (r : Realm) (x y : Number)
    (delegated : Number.exponentiate x y = .approximate x y) :
    mathMethod r .pow [.number x,.number y] = .done (.number (r.power x y)) := by
  have h : interpret (Math.pow r.options (.number x) (.number y)) =
      Program.done (.approximate x y) := by
    change Program.done (Number.exponentiate x y) = _
    rw [delegated]
  simp only [mathMethod,argument,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,h]
  rfl

theorem pow_zero (r : Realm) :
    mathMethod r .pow [.number .nan,.number Number.negZero] = .done (.number Number.one) := rfl

theorem round_negative_half (r : Realm) :
    mathMethod r .round [.number (.finite true 0x3fe0000000000000)] =
      .done (.number Number.negZero) := by
  have h : Math.integerValue .round (.finite true 0x3fe0000000000000) = Number.negZero := by
    decide +kernel
  change Program.done (Value.number (Math.integerValue .round (.finite true 0x3fe0000000000000))) = _
  rw [h]

theorem preserve_negative_zero (r : Realm) :
    mathMethod r .sqrt [.number Number.negZero] = .done (.number Number.negZero) ∧
    mathMethod r (.unary .atanh) [.number Number.negZero] = .done (.number Number.negZero) ∧
    mathMethod r .atan2 [.number Number.negZero,.number Number.zero] =
      .done (.number Number.negZero) := ⟨rfl,rfl,rfl⟩

theorem delegated_quadrant (r : Realm) :
    mathMethod r .atan2 [.number (.inf true),.number (.inf true)] =
      .done (.number (r.mathPolicy.approximate (.atan2 (.inf true) (.inf true))
        (.multipleOfPi (-3) 4) rfl)) := rfl

theorem sum_needs_iterable (r : Realm) :
    mathMethod r .sumPrecise [] = .raise .typeError := rfl


/-- At 1 + 2^-11, the halfway case rounds toward the even binary16
significand. One binary64 step above the midpoint must round upward. -/
theorem half_precision_boundary (r : Realm) :
    mathMethod r .f16round [.number (.finite false 0x3ff0020000000000)] =
      .done (.number Number.one) ∧
    mathMethod r .f16round [.number (.finite false 0x3ff0020000000001)] =
      .done (.number (.finite false 0x3ff0040000000000)) := by
  have down : Buffer.Format.binary16.narrow (.finite false 0x3ff0020000000000) =
      Number.one := by decide +kernel
  have up : Buffer.Format.binary16.narrow (.finite false 0x3ff0020000000001) =
      .finite false 0x3ff0040000000000 := by decide +kernel
  exact ⟨congrArg (fun n => Program.done (Value.number n)) down,
         congrArg (fun n => Program.done (Value.number n)) up⟩

theorem single_precision_boundary (r : Realm) :
    mathMethod r .fround [.number (.finite false 0x3ff0000010000000)] =
      .done (.number Number.one) ∧
    mathMethod r .fround [.number (.finite false 0x3ff0000010000001)] =
      .done (.number (.finite false 0x3ff0000020000000)) := by
  have down : Buffer.Format.binary32.narrow (.finite false 0x3ff0000010000000) =
      Number.one := by decide +kernel
  have up : Buffer.Format.binary32.narrow (.finite false 0x3ff0000010000001) =
      .finite false 0x3ff0000020000000 := by decide +kernel
  exact ⟨congrArg (fun n => Program.done (Value.number n)) down,
         congrArg (fun n => Program.done (Value.number n)) up⟩

end Checks.MathMethods
