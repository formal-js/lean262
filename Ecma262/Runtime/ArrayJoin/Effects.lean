module

public import Ecma262.Runtime.ArrayPublic.Receiver
public import Ecma262.Runtime.DestructuringAudit.Fresh.Keys
public import Ecma262.Runtime.RegExpReplaceAudit.Captures

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}

/-- Unconditional Get, even for a hole. Use the current object's
internal method with the original object as receiver. -/
def readAt (δ : Dispatch) (o : ObjectId) (i : Nat) : Effect Value := fun h z out =>
  ∃ s, Number.ToString (.ofInt i) decimal s ∧ method δ o (.get (.str s) (.object o)) h z out

theorem readAt_eq (k : Value → Effect α) :
    followed (run δ (indexKey i)) (fun key =>
      followed (method δ o (.get key (.object o))) k) = followed (readAt δ o i) k := by
  rw [← CallAudit.followed_assoc]
  apply congrArg (fun p => followed p k)
  funext h z out
  apply propext
  simp only [followed,run,DestructuringAudit.Fresh.index_run,readAt]
  constructor
  · rintro (⟨_,_,⟨rfl,s,render,eq⟩,access⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq; exact ⟨_,render,access⟩
    · contradiction
  · rintro ⟨s,render,access⟩
    exact .inl ⟨_,_,⟨rfl,_,render,rfl⟩,access⟩

/-- In the range reached by LengthOfArrayLike, the key is exactly the
decimal spelling of the mathematical index. No hook runs to obtain it. -/
theorem bounded_key (safe : i < 2^53) :
    readAt δ o i h final out ↔
      ∃ key, Index.Spelling key i ∧ method δ o (.get key (.object o)) h final out := by
  constructor
  · rintro ⟨s,render,access⟩
    exact ⟨_,⟨s,rfl,Index.ofInt_digits i safe render⟩,access⟩
  · rintro ⟨_,⟨s,rfl,units⟩,access⟩
    obtain ⟨t,render⟩ := Number.ToString.total (.ofInt i) decimal
    have eq : t = s := Subtype.ext ((Index.ofInt_digits i safe render).trans units.symm)
    exact ⟨s,eq ▸ render,access⟩

/-- GetV boxes a primitive for lookup. Both [[Get]] and Call see the
original unboxed value as their receiver. -/
def invoked (δ : Dispatch) (r : Realm) (element : Value) (k : Key) (args : List Value) :=
  followed (objectFor r element) fun obj =>
  followed (method δ obj (.get k element)) fun f =>
    dispatchCall δ f element args

theorem run_invoked (k : Key) :
    run δ (invokeValue r v k args) = invoked δ r v k args := by
  simp only [invokeValue,getV,Bind.bind,run_bind,run_object,run_invoke,run_call,
    CallAudit.followed_assoc,invoked]

def field (δ : Dispatch) (r : Realm) (name : Option Key) (args : List Value)
    (element : Value) : Effect JSString :=
  if element ≠ .undefined ∧ element ≠ .null then
    match name with
    | some k => followed (invoked δ r element k args) (str δ r)
    | none => str δ r element
  else success JSString.empty

def visit (δ : Dispatch) (r : Realm) (o : ObjectId) (name : Option Key)
    (args : List Value) (i : Nat) :=
  followed (readAt δ o i) (field δ r name args)

def before (sep : JSString) (i : Nat) : Units :=
  if i > 0 then sep.val else []

/-- Intermediate results really are bounded Strings. In particular,
the separator must fit before the next Get may run. -/
def walk (read : Nat → Effect JSString) (sep : JSString) : Nat → Nat → JSString → Effect JSString
  | _,0,s => success s
  | i,n+1,s =>
    followed (concatenate (s.val ++ before sep i)) fun front =>
    followed (read i) fun text =>
    followed (concatenate (front.val ++ text.val)) fun joined =>
      walk read sep (i+1) n joined

private def extend (r : Realm) (o : ObjectId) (name : Option Key) (args : List Value)
    (i : Nat) (front : JSString) : Program (ForInStep JSString) := do
  let element ← Runtime.get o (← indexKey i)
  if element ≠ .undefined ∧ element ≠ .null then
    let v ← match name with
      | some k => invokeValue r element k args
      | none => pure element
    let s ← interpret (toJSString r.options v)
    return .yield (← buildString (front.val ++ s.val))
  else return .yield front

private def step (r : Realm) (o : ObjectId) (sep : JSString)
    (name : Option Key) (args : List Value) (i : Nat) (start : JSString) : Program (ForInStep JSString) :=
  if i > 0 then Program.bind (buildString (start.val ++ sep.val)) (extend r o name args i)
  else extend r o name args i start

private theorem run_extend (front : JSString) :
    run δ (extend r o name args i front) =
      followed (visit δ r o name args i) fun s =>
      followed (concatenate (front.val ++ s.val)) fun t => success (.yield t) := by
  simp only [extend,Runtime.get,Bind.bind,pure,run_bind,run_invoke,readAt_eq,visit,
    CallAudit.followed_assoc]
  apply congrArg (followed _)
  funext element
  unfold field
  split
  · cases name <;> simp only [run_bind,run_invoked,run_coercion,run_done,
      followed_success,str,CallAudit.followed_assoc,joined]
  · simp only [run_done,followed_success,JSString.empty,List.append_nil,concat_value]

private theorem run_step :
    run δ (step r o sep name args i initial) =
      followed (concatenate (initial.val ++ before sep i)) fun front =>
      followed (visit δ r o name args i) fun s =>
      followed (concatenate (front.val ++ s.val)) fun t => success (.yield t) := by
  unfold step before
  split
  · rw [run_bind,joined]
    exact congrArg (followed _) (funext run_extend)
  · rw [List.append_nil,concat_value,followed_success,run_extend]

private def collect (r : Realm) (o : ObjectId) (sep : JSString)
    (name : Option Key) (args : List Value) (i n : Nat) (start : JSString) : Program JSString :=
  Program.bind (forIn (List.range' i n) start (step r o sep name args)) Program.done

private theorem run_collect :
    run δ (collect r o sep name args i n initial) =
      walk (visit δ r o name args) sep i n initial := by
  induction n generalizing i initial with
  | zero =>
    simp only [collect,List.range'_zero,List.forIn_nil,walk,pure,run_bind,
      run_done,followed_success]
  | succ n ih =>
    simp only [collect,List.range'_succ,List.forIn_cons,Bind.bind,run_bind,run_step,walk,
      CallAudit.followed_assoc,followed_success]
    repeat' (apply congrArg (followed _); funext s)
    simpa only [collect,run_bind] using ih (i := i+1) (initial := s)

theorem run_indexed : run δ (ArrayFn.joinIndexedProperties r o n sep name args) =
    walk (visit δ r o name args) sep 0 n JSString.empty := by
  unfold ArrayFn.joinIndexedProperties
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  exact run_collect

end Ecma262.Runtime.ArrayJoin
