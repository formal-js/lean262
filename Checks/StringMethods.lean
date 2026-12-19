import Ecma262.Runtime.StringMethods

namespace Checks.StringMethods
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
open Ecma262 Ecma262.Runtime Ecma262.Runtime.StringFn

theorem repeated_length (fill : Units) (n : Nat) :
    (List.replicate n fill).flatten.length = fill.length * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.mul_succ,Nat.add_comm]

theorem matchPositions_sound (s needle : JSString) (start : Nat) :
    ∀ i ∈ matchPositions s needle start, start ≤ i ∧
      i + needle.val.length ≤ s.val.length ∧ JSString.matchAt s needle i = true := by
  induction start using matchPositions.induct s needle with
  | case1 start miss => rw [matchPositions,miss]; simp
  | case2 start first hit ih =>
    intro i mem
    rw [matchPositions,hit] at mem
    have bounds := index_bounds hit
    rcases List.mem_cons.mp mem with eq | prev
    · subst i
      exact ⟨bounds.1,bounds.2,List.find?_some hit⟩
    · obtain ⟨lo,hi,matched⟩ := ih i prev
      exact ⟨by omega,hi,matched⟩

theorem no_overlap (s needle : JSString) (start : Nat) :
    (matchPositions s needle start).Pairwise
      (fun i j => i < j ∧ i + needle.val.length ≤ j) := by
  induction start using matchPositions.induct s needle with
  | case1 start miss => rw [matchPositions,miss]; simp
  | case2 start first hit ih =>
    rw [matchPositions,hit]
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro j mem
    have lo := (matchPositions_sound _ _ _ _ mem).1
    omega

theorem non_generic (r : Realm) (op : StringMethod) (args : List Value) :
    stringMethod r op .null args = Program.raise .typeError := by
  cases op <;> rfl

theorem pad_no_coercion (r : Realm) (s : JSString) (v : Value) :
    stringMethod r .padStart (.string s) [.undefined,v] = Program.done (.string s) := by
  rfl

theorem empty_constructor (r : Realm) :
    stringConstructor r none [] = .done (.string JSString.empty) := rfl

theorem symbol_construction_rejected (r : Realm) (fn : ObjectId) (sym : SymbolId) :
    stringConstructor r (some fn) [.symbol sym] = .raise .typeError := rfl

theorem repeat_infinity (r : Realm) (s : JSString) (sign : Bool) :
    stringMethod r .«repeat» (.string s) [.number (.inf sign)] = .raise .rangeError := rfl

theorem negative_code_unit (r : Realm) (h : Heap) (δ : Dispatch) :
    Runs δ h (stringStatic r .fromCharCode [.number (Number.unaryMinus .one)]) h
      (.ok (.string ⟨[65535],by decide⟩)) := by
  exact .step (.string (us := [65535]) (by decide)) .done

theorem negative_code_point (r : Realm) :
    stringStatic r .fromCodePoint [.number (Number.unaryMinus .one)] = .raise .rangeError := rfl

theorem code_point_pair (r : Realm) (h : Heap) (δ : Dispatch) :
    Runs δ h (stringStatic r .fromCodePoint [.number (Number.ofInt 128512)]) h
      (.ok (.string ⟨[55357,56832],by decide⟩)) := by
  exact .step (.string (us := [55357,56832]) (by decide)) .done

theorem pair_at_first (r : Realm) :
    stringMethod r .codePointAt (.string ⟨[55357,56832], by decide⟩) [] =
      .done (.number (Number.ofInt 128512)) := by rfl

theorem pair_at_last (r : Realm) :
    stringMethod r .codePointAt (.string ⟨[55357,56832], by decide⟩) [.number .one] =
      .done (.number (Number.ofInt 56832)) := by rfl

theorem split_surrogate_pair :
    splitText ⟨[55357,56832], by decide⟩ JSString.empty 2 =
      [singleton 55357,singleton 56832] := by rfl

theorem fallback_to_first_digit (capture : JSString) :
    numericRef 49 [50] [some capture] = (capture.val,1) := rfl

theorem leading_zero_in_reference (capture : JSString) :
    numericRef 48 [49] [some capture] = (capture.val,2) := rfl

theorem undefined_capture :
    numericRef 49 [] [none] = ([],1) := rfl

theorem named_missing (r : Realm) (s : JSString) (n : Nat) (tail : Units) :
    substitutionStep r JSString.empty s n [] none 36 (60 :: tail) =
      .done ([36,60],1) := rfl

theorem substitution_run (r : Realm) (h : Heap) (δ : Dispatch) :
    Runs δ h (getSubstitution r (lit "b") (lit "abc") 1 [] none (lit "$&$$")) h
      (.ok (lit "b$")) := by
  refine .loop (.more (h' := h) (next := (lit "b",[36,36])) ?_
    (.more (h' := h) (next := (lit "b$",[])) ?_ (.stop .done))) .done
  · exact .step (.string (lit "b").property) .done
  · exact .step (.string (lit "b$").property) .done

end Checks.StringMethods
