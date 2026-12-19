module

public import Ecma262.Runtime.RegExpPublic.Members
public import Ecma262.Runtime.RegExpMatchAllAudit.Public
public import Ecma262.Runtime.RegExpReplaceAudit
public import Ecma262.Runtime.RegExpInstances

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

open RegExpPublic (Member Installed Link)
open PromiseAudit (Code)
open ArrayPublic (observe)

inductive Op where
  | exec | test

def Op.code : Op → RegExpMethod
  | .exec => .exec
  | .test => .test

def Op.member : Op → Member
  | .exec => .exec
  | .test => .test

def target (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) :
    Op → Effect (Option ObjectId)
  | .exec => intrinsic δ r obj s
  | .test => execute δ r obj s

def project (found : Option ObjectId) : Op → Value
  | .exec => (found.map Value.object).getD .null
  | .test => .boolean found.isSome

def after (δ : Dispatch) (r : Realm) (op : Op) (obj : ObjectId) (arg : Value) : Effect Value :=
  followed (str δ r arg) fun s =>
  followed (target δ r obj s op) fun result => success (project result op)

/-- The brand gate precedes input conversion only for exec. Test rejects
primitive receivers up front and consults the possibly overridden exec
property only after conversion. -/
def effect (δ : Dispatch) (r : Realm) (op : Op) (recv arg : Value) : Effect Value :=
  match recv, op with
  | .object obj, .exec => followed (objectSlot obj) fun c =>
      if c.regExpMatcher then after δ r .exec obj arg else ReferenceRecords.failure .typeError
  | .object obj, .test => after δ r .test obj arg
  | _, _ => ReferenceRecords.failure .typeError

theorem run_exec : run δ (regExpExecMethod r recv arg) = effect δ r .exec recv arg := by
  cases recv <;> try exact run_raise _
  simp only [regExpExecMethod,effect,requireRegExp,requireObject,Bind.bind,pure,run_bind,
    run_coercion,run_intrinsic,run_done,run_read,followed_success,followed_assoc]
  congr 1
  funext c
  split <;> simp only [run_raise,followed_success,followed_failure,run_done] <;> rfl

theorem run_test : run δ (regExpTest r recv arg) = effect δ r .test recv arg := by
  cases recv <;> try exact run_raise _
  simp only [regExpTest,effect,requireObject,Bind.bind,pure,run_bind,run_coercion,run_execute,
    run_done,followed_success]
  rfl

theorem public_iff {op : Op} (code : Code r h fn (.regExpMethod op.code)) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      observe r fn (effect dispatch r op recv (argument args 0)) h f out := by
  apply RegExpMatchAllAudit.observed code
  cases op
  · exact run_exec
  · exact run_test

theorem installed (ok : Installed r h) (op : Op) (recv : Value) (args : List Value) :
    ∃ fn, Link r h op.member fn ∧ ∀ f out, Runs dispatch h (call (.object fn) recv args) f out ↔
      observe r fn (effect dispatch r op recv (argument args 0)) h f out := by
  obtain ⟨fn,link⟩ := ok.members op.member (by cases op <;> rfl)
  refine ⟨fn,link,fun _ _ => public_iff ?_⟩
  cases op <;> exact link.code

theorem after_ok {op : Op} :
    after δ r op obj arg h f (.ok v) ↔
      ∃ mid s result, str δ r arg h mid (.ok s) ∧ target δ r obj s op mid f (.ok result) ∧
        v = project result op := by
  simp only [after,followed_ok,success,Except.ok.injEq]
  constructor
  · rintro ⟨_,_,convert,_,_,go,rfl,rfl⟩
    exact ⟨_,_,_,convert,go,rfl⟩
  · rintro ⟨_,_,_,convert,go,rfl⟩
    exact ⟨_,_,convert,_,_,go,rfl,rfl⟩

theorem after_error {op : Op} :
    after δ r op obj arg h f (.error err) ↔ str δ r arg h f (.error err) ∨
      ∃ mid s, str δ r arg h mid (.ok s) ∧ target δ r obj s op mid f (.error err) := by
  simp [after,followed_error,success]

theorem exec_at (live : h.objects obj = some c) :
    effect δ r .exec (.object obj) arg h f out ↔
      if c.hasInternalSlot .RegExpMatcher then after δ r .exec obj arg h f out
      else f = h ∧ out = .error (.fault .typeError) := by
  rw [effect,object_at live,RegExpInstances.brand_iff]
  split <;> rfl

end Ecma262.Runtime.RegExpExecAudit
