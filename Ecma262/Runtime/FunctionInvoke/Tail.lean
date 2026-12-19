module

public import Ecma262.Runtime.FunctionInvoke.Arguments
public import Ecma262.Runtime.FunctionPrototype.Public

@[expose] public section

namespace Ecma262.Runtime.FunctionInvoke
open ReferenceRecords
open RegExpReplaceAudit (decimalKey run_decimal readKey readLength run_length length_bound)
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {fn o obj proto target : ObjectId} {args xs : List Value}
  {v x y recv value array ctor : Value} {n i : Nat}
  {c : Cell} {e reason : Abrupt}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

open FunctionPrototype (Link Installed Op publicCall observed installed)
open WeakConstructors (enter)
open CollectionAbrupt (Published)

def supplied (δ : Dispatch) (r : Realm) (array : Value) : Effect (List Value) :=
  if array = .undefined ∨ array = .null then success [] else arguments δ r array

/-- The argument is already a language value. There is no ToObject
on the receiver. Release execution resources after
the array-like object has supplied its arguments. The logical realm
remains current until the next callee pushes its own context. -/
def tailCall (δ : Dispatch) (ctor recv : Value) (xs : List Value) : Effect Value :=
  fun h final out => dispatchCall δ ctor recv xs {h with contexts := releaseTop h.contexts} final out

def forward (δ : Dispatch) (ctor recv : Value) (items : Effect (List Value)) :=
  followed (slot Cell.callable ctor) fun yes =>
    if yes then followed items (tailCall δ ctor recv) else failure .typeError

def callSteps (δ : Dispatch) (ctor : Value) (args : List Value) :=
  forward δ ctor (argument args 0) (success args.tail)

def applySteps (δ : Dispatch) (r : Realm) (ctor : Value) (args : List Value) :=
  forward δ ctor (argument args 0) (supplied δ r (argument args 1))

theorem released (δ : Dispatch) (ctor recv : Value) (xs : List Value) :
    followed releaseFrame (fun _ => dispatchCall δ ctor recv xs) = tailCall δ ctor recv xs := by
  funext h final out
  exact propext (releaseFrame_iff true _)

theorem run_functionCall :
    run δ (functionCall ctor recv xs) = forward δ ctor recv (success xs) := by
  simp only [functionCall,forward,Bind.bind,run_bind,run_callable,followed_success]
  apply congrArg (followed _)
  funext b
  cases b
  · exact run_raise _
  · simp only [ite_true,run_bind,run_prepare,run_call,released]

theorem run_functionApply :
    run δ (functionApply r ctor recv array) = forward δ ctor recv (supplied δ r array) := by
  simp only [functionApply,forward,Bind.bind,run_bind,run_callable]
  apply congrArg (followed _)
  funext b
  cases b
  · exact run_raise _
  · simp only [ite_true,supplied]
    split <;> simp only [pure,run_done,run_list,run_bind,run_prepare,run_call,released]

theorem builtin_call (fn : ObjectId) :
    run δ (builtinCall r fn Op.call.code ctor args opts) = callSteps δ ctor args :=
  run_functionCall

theorem builtin_apply (fn : ObjectId) :
    run δ (builtinCall r fn Op.apply.code ctor args opts) = applySteps δ r ctor args :=
  run_functionApply

theorem public_call (ins : Installed r h) :
    ∃ fn, Link r h .call fn ∧ ∀ f out,
      Runs dispatch h (publicCall r .call ctor args) f out ↔
        ArrayPublic.observe r fn (callSteps dispatch ctor args) h f out :=
  installed ins .call builtin_call

theorem public_apply (ins : Installed r h) :
    ∃ fn, Link r h .apply fn ∧ ∀ f out,
      Runs dispatch h (publicCall r .apply ctor args) f out ↔
        ArrayPublic.observe r fn (applySteps dispatch r ctor args) h f out :=
  installed ins .apply builtin_apply

variable {items : Effect (List Value)} {out : Outcome Value}

theorem forward_live (found : h.objects target = some c) (ok : c.callable = true) :
    forward δ (.object target) recv items h final out ↔
      followed items (tailCall δ (.object target) recv) h final out := by
  rw [forward,callable_at found,ok,ite_eq_left rfl]

theorem forward_failed (found : h.objects target = some c) (no : c.callable = false) :
    forward δ (.object target) recv items h final out ↔
      final = h ∧ out = .error (.fault .typeError) := by
  rw [forward,callable_at found,no]
  rfl

theorem forward_primitive (primitive : ∀ id, ctor ≠ .object id) :
    forward δ ctor recv items = failure .typeError := by
  have non : slot Cell.callable ctor = success false := by
    cases ctor <;> first | rfl | exact absurd rfl (primitive _)
  rw [forward,non,followed_success]
  rfl

theorem tail_iff :
    tailCall δ (.object target) recv xs h final out ↔
      ∃ cell, h.objects target = some cell ∧
        if cell.callable then
          method δ target (.call recv xs) {h with contexts := releaseTop h.contexts} final out
        else final = {h with contexts := releaseTop h.contexts} ∧ out = .error (.fault .typeError) := by
  unfold tailCall dispatchCall
  cases slot : h.objects target with
  | none => simp [followed,objectSlot,slot]
  | some cell =>
    have current : ({h with contexts := releaseTop h.contexts} : Heap).objects target = some cell := slot
    rw [object_at current]
    cases eq : cell.callable <;> simp [eq,ReferenceRecords.failure]

theorem tail_call (found : h.objects target = some c) (ok : c.callable = true) :
    tailCall δ (.object target) recv xs h final out ↔
      method δ target (.call recv xs) {h with contexts := releaseTop h.contexts} final out := by
  rw [tail_iff]
  simp [found,ok]

/-- A freshly entered built-in has no evaluation state to retain.
Its realm and function identity stay current through the tail dispatch. -/
theorem release_enter (h : Heap) (r : Realm) (fn : ObjectId) :
    releaseTop (enter h r fn).contexts = (enter h r fn).contexts := rfl

/-- The logical built-in context remains available to a target which
does work before entering a new callee, such as a callable proxy. -/
theorem call_method (found : h.objects target = some c) (ok : c.callable = true) :
    callSteps δ (.object target) args (enter h r fn) final out ↔
      method δ target (.call (argument args 0) args.tail) (enter h r fn) final out := by
  have live : (enter h r fn).objects target = some c := found
  rw [callSteps,forward_live live ok,followed_success,tail_call live ok]
  rfl

theorem apply_method (found : h.objects target = some c) (ok : c.callable = true)
    (short : argument args 1 = .undefined ∨ argument args 1 = .null) :
    applySteps δ r (.object target) args (enter h r fn) final out ↔
      method δ target (.call (argument args 0) []) (enter h r fn) final out := by
  have live : (enter h r fn).objects target = some c := found
  rw [applySteps,forward_live live ok,supplied,ite_eq_left short,followed_success,tail_call live ok]
  rfl

end Ecma262.Runtime.FunctionInvoke
