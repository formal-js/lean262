module

public import Ecma262.Runtime.RegExpExecAudit.First

@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open RegExp (MatchResult)
open TemplateAudit (Exact Arrays nonindex shape_put)
open ArrayInstances (initial_properties replace shape_of_array)

/-- Even an alleged *abrupt* outcome of the result-construction algorithm
must respect Match Record bounds. ArrayCreate and the first two writes
cannot preempt the bounds check under ordinary array dispatch. -/
theorem bounds {m : MatchResult} {pattern : Grammar.Node} {d : Bool} {o : Outcome ObjectId}
    (arrays : Arrays δ) (go : Runs δ h (regExpResultArray r s i m pattern d) f o) :
    i ≤ m.stop ∧ m.stop ≤ s.val.length := by
  simp only [regExpResultArray,Bind.bind] at go
  split at go
  case isFalse => exact (EnvironmentRecords.no_required go).elim
  rename_i yes
  have small : m.captures.length + 1 < 2^32 := by omega
  obtain ⟨_,_,made,tail⟩ := Conventions.steps_iff.mp go
  rw [ArrayInstances.create_iff,ite_eq_left small] at made
  obtain ⟨arr,_,rfl,eq⟩ := made
  cases eq
  let base := ArrayInstances.initial r (m.captures.length + 1)
  let indexed := {base with base := base.base.put (key "index") ⟨.data (.number (.ofInt i)) true,true,true⟩}
  have valid := (initial_properties r none small).1
  have other : Ordinary.arrayIndex (key "index") = none := by decide +kernel
  have one : Exact δ (h.set arr base)
      (createDataPropertyOrThrow arr (key "index") (.number (.ofInt i)))
      ((h.set arr base).set arr indexed) () :=
    nonindex arrays (Heap.get_set ..) valid (by decide) other rfl
  obtain ⟨_,_,write,tail⟩ := Conventions.steps_iff.mp tail
  obtain ⟨rfl,rfl⟩ := (one _ _).mp write
  obtain ⟨_,_,shape⟩ := shape_of_array valid
  have ok : Invariants.arrayObject indexed :=
    replace valid (shape_put shape (by decide) (by simp [other]) _)
  obtain ⟨_,_,write,tail⟩ := Conventions.steps_iff.mp tail
  have two := nonindex arrays (Heap.get_set (h.set arr base) arr indexed) ok
    (k := key "input") (by decide) (by decide +kernel)
    (d := dataDescriptor (.string s)) (p := ⟨.data (.string s) true,true,true⟩) rfl
  obtain ⟨rfl,rfl⟩ := (two _ _).mp write
  obtain ⟨_,_,grab,_⟩ := Conventions.steps_iff.mp tail
  simp only [getMatchString,matchBounds,decide_eq_true_eq] at grab
  split at grab
  · assumption
  · exact (EnvironmentRecords.no_required grab).elim

end Ecma262.Runtime.RegExpExecAudit
