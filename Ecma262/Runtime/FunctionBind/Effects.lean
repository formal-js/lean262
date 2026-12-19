module

public import Ecma262.Runtime.FunctionBind.Metadata

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionBind
open ReferenceRecords
open OperatorsAudit (followed_assoc)
open FunctionPrototype (Installed Link publicCall)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h final : Heap} {obj target : ObjectId}
  {boundThis recv : Value} {before args : List Value} {c : Cell}
local notation "dispatch" => ecmaDispatch initial opts host policy

def finish (δ : Dispatch) (target obj : ObjectId) (n : Number) : Effect Value :=
  followed (run δ (setFunctionLength obj n)) fun _ =>
  followed (method δ target (.get (key "name") (.object target))) fun name =>
  followed (run δ (setFunctionName obj (.inl (.str (rawName name))) (some (lit "bound"))))
    fun _ => success (.object obj)

def bind (δ : Dispatch) (recv boundThis : Value) (before : List Value) : Effect Value :=
  match recv with
  | .object target => followed (objectSlot target) fun c =>
      if c.callable then
        followed (create δ target boundThis before) fun obj =>
        followed (length δ target before.length) (finish δ target obj)
      else failure .typeError
  | _ => failure .typeError

private def complete (target obj : ObjectId) (n : Number) : Program Value := do
  setFunctionLength obj n
  let v ← get target (key "name")
  setFunctionName obj (.inl (.str (rawName v))) (some (lit "bound"))
  return .object obj

private theorem run_complete (n : Number) :
    run δ (complete target obj n) = finish δ target obj n := by
  simp only [complete,finish,Bind.bind,get,run_bind,run_invoke]
  congr 1; funext a; congr 1; funext b; congr 1; funext c; exact run_done _

private def measure (target obj : ObjectId) (count : Nat) : Program Value := do
  if ← hasOwnProperty target lengthKey then
    if let .number n ← get target lengthKey then
      if n = .inf false then return ← complete target obj n
      else return ← complete target obj (Number.ofInt (n.intForBits.toNat - count : Nat))
  complete target obj .zero

private theorem run_measure (count : Nat) :
    run δ (measure target obj count) =
      followed (length δ target count) (finish δ target obj) := by
  simp only [measure,hasOwnProperty,Bind.bind,get,run_bind,run_invoke,length,followed_assoc,
    pure,run_done,followed_success]
  congr 1; funext d
  split
  · rw [run_bind,run_invoke,followed_assoc]; congr 1; funext v
    rw [followed_success]; cases v <;> try exact run_complete _
    rename_i n
    simp only [← code_length]
    split <;> exact run_complete _
  · rw [followed_success]; exact run_complete _

theorem run_bind_function : run δ (functionBind recv boundThis before) = bind δ recv boundThis before := by
  cases recv <;> try exact run_raise _
  rename_i target
  change run δ (Program.bind (isCallable (.object target)) (fun yes =>
    if yes then Program.bind (boundFunctionCreate target boundThis before)
      (fun obj => measure target obj before.length)
    else .raise .typeError)) = _
  simp only [isCallable,Bind.bind,run_bind,run_read,pure,run_done,followed_assoc,followed_success,bind]
  congr 1; funext cell; split
  · rw [run_bind,run_create]; congr 1; funext obj; exact run_measure _
  · exact run_raise _

theorem installed (ins : Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h .bind fn ∧
      ∀ f out, Runs dispatch h (publicCall r .bind recv args) f out ↔
        ArrayPublic.observe r fn (bind dispatch recv (argument args 0) args.tail) h f out :=
  FunctionPrototype.installed ins .bind fun _ => run_bind_function

theorem not_callable (live : h.objects target = some c) (bad : c.callable = false) :
    bind δ (.object target) boundThis before h = failure .typeError h := by
  funext z out
  simp [bind,followed,objectSlot,live,and_assoc,bad]

theorem callable (live : h.objects target = some c) (good : c.callable = true) :
    bind δ (.object target) boundThis before h =
      (followed (create δ target boundThis before) fun obj =>
        followed (length δ target before.length) (finish δ target obj)) h := by
  funext z out
  simp [bind,followed,objectSlot,live,and_assoc,good]

end Ecma262.Runtime.FunctionBind
