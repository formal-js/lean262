module

public import Ecma262.Runtime.OperatorsAudit.Binary
public import Ecma262.Runtime.ObjectPublic
public import Ecma262.Runtime.ReflectAuditEffects
public import Ecma262.Runtime.ArrayJoin.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectInheritance
open ReferenceRecords OperatorsAudit
open ObjectPublic (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r initial : Realm} {h f : Heap} {obj : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv v proto : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def inspect (δ : Dispatch) (r : Realm) (v : Value) : Effect Value :=
  followed (objectFor r v) fun obj =>
  followed (method δ obj .getProto) fun parent => success (protoValue parent)

theorem run_get : run δ (ObjectFn.getPrototypeOf r v) = inspect δ r v := by
  simp only [ObjectFn.getPrototypeOf,Bind.bind,pure,run_bind,run_object,run_invoke,run_done,inspect]

def attempt (δ : Dispatch) (obj : ObjectId) (parent : Option ObjectId) (result : Value) :=
  followed (method δ obj (.setProto parent)) fun ok =>
    if ok then success result else failure .typeError

/-- Both algorithms reject nullish receivers before inspecting the
proposed parent. The legacy setter silently ignores invalid parents. -/
def changeParent (δ : Dispatch) (legacy : Bool) (v proto : Value) : Effect Value :=
  let result := if legacy then Value.undefined else v
  let adopt := fun parent => match v with
    | .object obj => attempt δ obj parent result
    | _ => success result
  match v with
  | .null | .undefined => failure .typeError
  | _ => match proto with
    | .object p => adopt (some p)
    | .null => adopt none
    | _ => if legacy then success .undefined else failure .typeError

private theorem tested (p : Program Bool) (val : Value) :
    run δ (do checkSuccess p; return val) =
      followed (run δ p) (fun ok => if ok then success val else failure .typeError) := by
  simp only [checkSuccess,Bind.bind,pure,run_bind,followed_assoc]
  congr 1
  funext ok
  cases ok <;> simp only [Bool.false_eq_true,ite_false,ite_true,run_done,run_raise,
    followed_failure,followed_success]

private theorem update (p : Option ObjectId) (val : Value) :
    run δ (do checkSuccess (invoke obj (.setProto p)); return val) = attempt δ obj p val := by
  rw [tested,run_invoke]; rfl

theorem run_set :
    run δ (ObjectFn.setPrototypeOf v proto) = changeParent δ false v proto := by
  cases v <;> cases proto <;>
    first | exact run_raise _ | exact run_done _ | exact update _ _

theorem run_setter :
    run δ (ObjectProto.setProto v proto) = changeParent δ true v proto := by
  cases v <;> cases proto <;>
    first | exact run_raise _ | exact run_done _ | exact update _ _

theorem attempt_ok :
    attempt δ obj parent result h f (.ok v) ↔
      method δ obj (.setProto parent) h f (.ok true) ∧ v = result := by
  rw [attempt,followed_ok]
  constructor
  · rintro ⟨m,(_|_),done,ok⟩
    · cases ok.2
    · obtain ⟨rfl,eq⟩ := ok
      exact ⟨done,Except.ok.inj eq⟩
  · rintro ⟨done,rfl⟩
    exact ⟨_,true,done,rfl,rfl⟩

theorem attempt_error :
    attempt δ obj parent result h f (.error err) ↔
      method δ obj (.setProto parent) h f (.error err) ∨
      (method δ obj (.setProto parent) h f (.ok false) ∧ err = .fault .typeError) := by
  rw [attempt,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨m,(_|_),done,ok⟩
    · obtain ⟨rfl,eq⟩ := ok
      exact ⟨done,Except.error.inj eq⟩
    · cases ok.2
  · rintro ⟨done,rfl⟩
    exact ⟨_,false,done,rfl,rfl⟩

theorem installed_get (ins : Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h (.ctor .getPrototypeOf) fn ∧ ∀ f out,
      Runs dispatch h (publicCall r (.ctor .getPrototypeOf) recv args) f out ↔
      ArrayPublic.observe r fn (inspect dispatch r (argument args 0)) h f out :=
  ObjectPublic.installed ins _ rfl run_get

theorem installed_set (ins : Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h (.ctor .setPrototypeOf) fn ∧ ∀ f out,
      Runs dispatch h (publicCall r (.ctor .setPrototypeOf) recv args) f out ↔
      ArrayPublic.observe r fn
        (changeParent dispatch false (argument args 0) (argument args 1)) h f out :=
  ObjectPublic.installed ins _ rfl run_set

theorem same (ins : Installed r h) :
    Runs dispatch h (publicCall r (.ctor .is) recv args) f out ↔
      f = h ∧ out = .ok (.boolean (decide (argument args 0 = argument args 1))) := by
  obtain ⟨fn,link⟩ := ins.methods (.ctor .is) rfl
  rw [ObjectPublic.observed (sem := success (.boolean (decide (argument args 0 = argument args 1))))
    ins link (run_done _)]
  cases out <;> simp [ArrayPublic.observe,success,and_assoc]
  exact and_comm

end Ecma262.Runtime.ObjectInheritance
