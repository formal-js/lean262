module

public import Ecma262.Runtime.StringAudit.Size

@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords OperatorsAudit
open SubstitutionAudit (str regexp run_regexp Occurs first absent)
open CallAudit (followed_assoc)
open StringFn (indexResult clamp_le)
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

variable {s needle : JSString} {i a : Nat}
    {δ : Dispatch} {r : Realm} {recv arg pos : Value}

/-- The implementation compares the actual prefix even when fewer
units remain than were requested. An oversized needle cannot match. -/
theorem match_iff (bound : i ≤ s.val.length) :
    JSString.matchAt s needle i = true ↔ Occurs s needle i := by
  rw [JSString.matchAt,beq_iff_eq]
  constructor
  · intro hit
    have size := congrArg List.length hit
    rw [List.length_take,List.length_drop] at size
    exact ⟨by omega,hit⟩
  · exact fun hit => hit.2

def ends (s needle : JSString) (j : Nat) : Bool :=
  if j < needle.val.length then false else JSString.matchAt s needle (j - needle.val.length)

theorem ends_iff (bound : a ≤ s.val.length) :
    ends s needle a = true ↔ ∃ i, i + needle.val.length = a ∧ Occurs s needle i := by
  unfold ends
  split
  · exact ⟨fun h => (nomatch h),fun ⟨_,eq,_⟩ => by omega⟩
  rw [match_iff (by omega)]
  exact ⟨fun h => ⟨_,by omega,h⟩,fun ⟨j,eq,hit⟩ => by rwa [show a - needle.val.length = j by omega]⟩

theorem includes_iff : (JSString.indexOf s needle a).isSome = true ↔
    ∃ i, a ≤ i ∧ Occurs s needle i := by
  cases search : JSString.indexOf s needle a with
  | none => exact ⟨fun h => (nomatch h),fun ⟨i,lo,hit⟩ => (absent.mp search i lo hit).elim⟩
  | some i =>
    obtain ⟨lo,hit,_⟩ := first.mp search
    exact ⟨fun _ => ⟨i,lo,hit⟩,fun _ => rfl⟩

def Last (s needle : JSString) (a i : Nat) : Prop :=
  i ≤ a ∧ Occurs s needle i ∧ ∀ j, i < j → j ≤ a → ¬ Occurs s needle j

theorem last_iff (bound : a + needle.val.length ≤ s.val.length) :
    JSString.lastIndexOf s needle a bound = some i ↔ Last s needle a i := by
  rw [JSString.lastIndexOf,List.find?_eq_some_iff_getElem]
  simp only [JSString.matchAt,beq_iff_eq,List.getElem_reverse,List.getElem_range,List.length_reverse,
    List.length_range,Bool.not_eq_true',beq_eq_false_iff_ne,Nat.add_sub_cancel]
  constructor
  · rintro ⟨text,d,limit,rfl,prior⟩
    refine ⟨by omega,⟨by omega,text⟩,?_⟩
    intro j lo hi yes
    have n := prior (a-j) (by omega)
    rw [show a - (a-j) = j by omega] at n
    exact n yes.2
  · rintro ⟨hi,⟨_,text⟩,prior⟩
    refine ⟨text,a-i,by omega,by omega,?_⟩
    intro j small eq
    exact prior _ (by omega) (by omega) ⟨by omega,eq⟩

theorem last_absent (bound : a + needle.val.length ≤ s.val.length) :
    JSString.lastIndexOf s needle a bound = none ↔ ∀ i, i ≤ a → ¬Occurs s needle i := by
  rw [JSString.lastIndexOf_none_iff]
  exact ⟨fun h i hi hit => h i hi hit.2,fun h i hi hit => h i hi ⟨by omega,hit⟩⟩

theorem empty_search (s : JSString) (n : Extended) :
    let i := n.clamp s.val.length
    JSString.indexOf s JSString.empty i = some i ∧
    JSString.lastIndexOf s JSString.empty i (clamp_le n _) = some i ∧
    JSString.matchAt s JSString.empty i = true ∧ ends s JSString.empty i = true := by
  let i := n.clamp s.val.length
  have bound : i ≤ s.val.length := clamp_le n _
  have at_i : Occurs s JSString.empty i := ⟨bound,rfl⟩
  exact ⟨first.mpr ⟨Nat.le_refl _,at_i,fun _ _ _ _ => by omega⟩,
    (last_iff bound).mpr ⟨Nat.le_refl _,at_i,fun _ _ _ _ => by omega⟩,
    (match_iff bound).mpr at_i,(ends_iff bound).mpr ⟨i,rfl,at_i⟩⟩

def needleText (δ : Dispatch) (r : Realm) (arg : Value) : Effect JSString :=
  match arg with
  | .object o => followed (regexp δ r o) fun yes =>
    if yes then ReferenceRecords.failure .typeError else str δ r arg
  | _ => str δ r arg

theorem run_needle :
    run δ (StringFn.searchText r arg) = needleText δ r arg := by
  cases arg <;> first | exact run_coercion _ | skip
  simp only [StringFn.searchText,needleText,str,Bind.bind,run_bind,run_regexp,run_if,run_raise,run_coercion]

def offset (δ : Dispatch) (r : Realm) (v : Value) (len : Nat) :=
  followed (coercion δ (toIntegerOrInfinity r.options v)) fun n => success (n.clamp len)

def predicate (δ : Dispatch) (r : Realm) (recv arg pos : Value)
    (fromEnd : Bool) (test : JSString → JSString → Nat → Bool) : Effect Value :=
  followed (text δ r recv) fun s =>
  followed (needleText δ r arg) fun needle =>
  followed (if fromEnd ∧ pos = .undefined then success s.val.length else offset δ r pos s.val.length)
    fun i => success (.boolean (test s needle i))

theorem run_starts : run δ (StringFn.startsWith r recv arg pos) =
    predicate δ r recv arg pos false JSString.matchAt := by
  simp only [StringFn.startsWith,StringFn.clamp,predicate,offset,Bind.bind,pure,run_bind,run_text,
    run_needle,run_coercion,run_done,Bool.false_eq_true,false_and,ite_false,followed_assoc,followed_success]

theorem run_includes : run δ (StringFn.includes r recv arg pos) =
    predicate δ r recv arg pos false (fun s needle i => (JSString.indexOf s needle i).isSome) := by
  simp only [StringFn.includes,StringFn.clamp,predicate,offset,Bind.bind,pure,run_bind,run_text,
    run_needle,run_coercion,run_done,Bool.false_eq_true,false_and,ite_false,followed_assoc,followed_success]

theorem run_ends : run δ (StringFn.endsWith r recv arg pos) =
    predicate δ r recv arg pos true ends := by
  by_cases undef : pos = .undefined <;>
    simp only [undef,true_and,ite_true,ite_false,StringFn.endsWith,StringFn.clamp,predicate,offset,
      Bind.bind,pure,run_bind,run_text,run_needle,run_coercion,run_done,run_if,followed_assoc,followed_success]
  all_goals
    apply congrArg (followed _)
    funext s
    apply congrArg (followed _)
    funext needle
    try apply congrArg (followed _); funext n
    unfold ends
    split <;> rfl


/-- Index methods deliberately skip the regexp guard. -/
def forwardIndex (δ : Dispatch) (r : Realm) (recv arg pos : Value) : Effect Value :=
  followed (text δ r recv) fun s =>
  followed (str δ r arg) fun needle =>
  followed (offset δ r pos s.val.length) fun i => success (indexResult (JSString.indexOf s needle i))

theorem run_index : run δ (StringFn.indexOf r recv arg pos) = forwardIndex δ r recv arg pos := by
  simp only [StringFn.indexOf,StringFn.clamp,forwardIndex,str,offset,Bind.bind,pure,run_bind,
    run_text,run_coercion,run_done,followed_assoc,followed_success]

def reverseOffset : Number → Extended
  | .nan => .inf false
  | .inf sign => .inf sign
  | n => .finite n.intForBits

def backward (s needle : JSString) (n : Number) : Option Nat :=
  if h : s.val.length < needle.val.length then none
  else
    let bound := s.val.length - needle.val.length
    let a := (reverseOffset n).clamp bound
    JSString.lastIndexOf s needle a (Nat.add_le_of_le_sub (Nat.le_of_not_lt h)
      (clamp_le (reverseOffset n) bound))

def reverseIndex (δ : Dispatch) (r : Realm) (recv arg pos : Value) : Effect Value :=
  followed (text δ r recv) fun s =>
  followed (str δ r arg) fun needle =>
  followed (coercion δ (toNumber r.options pos)) fun n =>
  success (indexResult (backward s needle n))

/-- Position conversion occurs even when the needle is too long.
NaN (including undefined) chooses the greatest possible start. -/
theorem run_last : run δ (StringFn.lastIndexOf r recv arg pos) = reverseIndex δ r recv arg pos := by
  simp only [StringFn.lastIndexOf,reverseIndex,str,Bind.bind,pure,run_bind,run_text,run_coercion]
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext needle
  apply congrArg (followed _)
  funext n
  unfold backward
  split
  · exact run_done _
  · cases n <;> exact run_done _

theorem last_empty (s : JSString) (n : Number) :
    backward s JSString.empty n = some ((reverseOffset n).clamp s.val.length) := by
  unfold backward
  rw [dite_eq_right (show ¬ s.val.length < JSString.empty.val.length from Nat.not_lt_zero _)]
  exact (empty_search s (reverseOffset n)).2.1

theorem rejected {o : ObjectId} {h mid f : Heap}
    (start : text δ r recv h mid (.ok s))
    (yes : regexp δ r o mid f (.ok true))
    (fromEnd : Bool) (test : JSString → JSString → Nat → Bool) (pos : Value) :
    predicate δ r recv (.object o) pos fromEnd test h f (.error (.fault .typeError)) :=
  .inl ⟨_,_,start,.inr ⟨_,.inl ⟨_,true,yes,rfl,rfl⟩,rfl⟩⟩

end Ecma262.Runtime.StringAudit
