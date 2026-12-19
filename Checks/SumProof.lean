import Ecma262.SumProof

namespace Checks.SumProof
open Ecma262 Ecma262.Number Ecma262.Math.Precise Ecma262.Runtime Ecma262.Runtime.SumProof

set_option exponentiation.threshold 2200
set_option maxRecDepth 4096

theorem empty : Correct [] negZero := (accumulator_iff _ _).mpr rfl

theorem only_negative_zeros (k : Nat) : Correct (List.replicate k negZero) negZero := by
  have all : ∀ v ∈ List.replicate k negZero, v = negZero := by simp
  have noNan : nan ∉ List.replicate k negZero := by simp [negZero]
  have noPos : inf false ∉ List.replicate k negZero := by simp [negZero]
  have noNeg : inf true ∉ List.replicate k negZero := by simp [negZero]
  simp only [Correct,noNan,noPos,noNeg,false_and,or_self,ite_false]
  rw [ite_eq_left all]; trivial

theorem exact_cancellation :
    Correct [negZero,zero,negZero] zero ∧
    Correct [one,negZero,one.unaryMinus] zero ∧
    Correct [one,.finite false 1,one.unaryMinus] (.finite false 1) ∧
    Correct [one,.finite true 1,one.unaryMinus] (.finite true 1) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply (accumulator_iff _ _).mpr; decide +kernel

def largest := finite false 0x7fefffffffffffff

theorem no_intermediate_overflow :
    Correct [largest,largest,largest.unaryMinus] largest ∧
    Correct [largest,largest] (.inf false) ∧
    Correct [largest.unaryMinus,largest.unaryMinus] (.inf true) := by
  refine ⟨?_,?_,?_⟩
  all_goals apply (accumulator_iff _ _).mpr; decide +kernel

def halfUlp := finite false 0x3ca0000000000000

theorem round_ties :
    Correct [one,halfUlp] one ∧
    Correct [.finite false 0x3ff0000000000001,halfUlp] (.finite false 0x3ff0000000000002) := by
  constructor <;> apply (accumulator_iff _ _).mpr <;> decide +kernel

theorem special_values (xs : List Number) :
    Correct (.nan :: xs) .nan ∧ Correct (.inf true :: .inf false :: xs) .nan := by
  simp [Correct]

variable (r : Realm) {it : IteratorRecord} {δ : Dispatch} {h h₁ h₂ h₃ h₄ : Heap}

theorem end_at_limit (done : Runs δ h (readNext r it) h₁ (.ok none)) :
    Runs δ h (Program.repeatFrom (Math.Sum.minusZero,limit) (advance r it))
      h₁ (.ok (.number negZero)) := by
  apply Conventions.repeat_iff.mpr
  refine .stop ?_
  rw [advance,take_value]
  exact done.bind_normal .done

theorem too_many_first (xs : List Number) (full : xs.length = limit)
    (read : Runs δ h (readNext r it) h₁ (.ok (some .undefined)))
    (fresh : h₁.objects err = none)
    (failure : Executes δ (h₁.set err (errorCell (r.errorProto (.native .rangeError))))
      (.invoke it.iterator (.get (key "return") (.object it.iterator))) h₂ (.error (.thrown v))) :
    Runs δ h (Program.repeatFrom (state xs) (advance r it))
      h₂ (.error (.thrown (.object err))) := by
  apply loop_iff.mpr
  exact .full read (Nat.le_of_eq full.symm) fresh (answer := .error (.thrown v))
    (.step failure .done)

theorem after_nan (nanStep : Runs δ h (readNext r it) h₁ (.ok (some (.number .nan))))
    (badStep : Runs δ h₁ (readNext r it) h₂ (.ok (some (.bigint z))))
    (fresh : h₂.objects err = none)
    (failure : Executes δ (h₂.set err (errorCell (r.errorProto (.native .typeError))))
      (.invoke it.iterator (.get (key "return") (.object it.iterator))) h₃ (.error (.thrown v))) :
    Runs δ h (Program.repeatFrom (state []) (advance r it)) h₃ (.error (.thrown (.object err))) := by
  apply loop_iff.mpr
  exact .more nanStep (by decide) (.invalid badStep (by decide) (by simp [Value.kind]) fresh
    (answer := .error (.thrown v)) (.step failure .done))

theorem failed_step (read : Runs δ h (readNext r it) h₁ (.error (.thrown v))) (xs : List Number) :
    Runs δ h (Program.repeatFrom (state xs) (advance r it)) h₁ (.error (.thrown v)) :=
  loop_iff.mpr (.failed read)

def callable : Cell := {base := Ordinary.create none, callable := true}

theorem exhausted_call (acquire : Runs δ h (getSyncIterator r (.object items))
    h₁ (.ok ⟨obj,.object method,false⟩))
    (live : h₁.objects method = some callable)
    (next : Executes δ h₁ (.invoke method (.call (.object obj) [])) h₂ (.ok (.object result)))
    (done : Executes δ h₂ (.invoke result (.get (key "done") (.object result)))
      h₃ (.ok (.boolean true))) :
    Runs δ h (mathMethod r .sumPrecise [.object items]) h₃ (.ok (.number negZero)) := by
  apply (normal_iff (.object items) (.number negZero)).mpr
  refine ⟨by simp,by simp,_,_,_,[],_,acquire,.empty,?_,by decide,rfl,empty⟩
  exact .step (.read live) (.step next (.step done .done))

theorem failure_in_return
    (acquire : Runs δ h (getSyncIterator r (.object items)) h₁ (.ok it))
    (bad : Runs δ h₁ (readNext r it) h₂ (.ok (some (.string s))))
    (fresh : h₂.objects err = none)
    (lookup : Executes δ (h₂.set err (errorCell (r.errorProto (.native .typeError))))
      (.invoke it.iterator (.get (key "return") (.object it.iterator))) h₃ (.ok (.object method)))
    (live : h₃.objects method = some callable)
    (fail : Executes δ h₃ (.invoke method (.call (.object it.iterator) [])) h₄ (.error (.thrown v))) :
    Runs δ h (exposeThrow r (builtinCall r fn (.math .sumPrecise) recv [.object items]))
      h₄ (.error (.thrown (.object err))) := by
  apply expose_thrown
  rw [SumProof.Evaluation,ite_eq_right (by simp [argument])]
  refine .inr ⟨_,_,acquire,.invalid bad (by decide) (by simp [Value.kind]) fresh
    (answer := .error (.thrown v)) ?_⟩
  exact .step lookup (.step (.read live) (.step (.read live) (.step fail .done)))

end Checks.SumProof
