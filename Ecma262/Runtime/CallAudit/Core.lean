module

public import Ecma262.Runtime.ReferenceRecords
public import Ecma262.Runtime.Syntax
public import Ecma262.Runtime.DynamicAudit.Eval

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.CallAudit
open ReferenceRecords Grammar

variable {δ : Dispatch} {r : Realm} {h final : Heap} {strict tail : Bool}
    {name : JSString} {source post : Operand} {fn : Value} {args : Arguments}

theorem followed_assoc (p : Effect α) (q : α → Effect β) (k : β → Effect γ) :
    followed (followed p q) k = followed p (fun a => followed (q a) k) := ReferenceRecords.followed_followed p q k

theorem on_success {p : Effect α} {q k : α → Effect β}
    (same : ∀ h mid a, p h mid (.ok a) → q a = k a) : followed p q = followed p k := by
  funext h final out
  apply propext
  unfold followed
  apply or_congr _ Iff.rfl
  exact exists_congr fun mid => exists_congr fun a =>
    and_congr_right fun yes => by rw [same h mid a yes]

def valueResult (action : Effect Value) : Effect Operand :=
  followed action fun v => success (.value v)

/-- Compare the non-property ReferencedName and SameValue with the
intrinsic of the evaluating realm. The reference is the original result
of evaluating the member, before GetValue may change a property key. -/
def direct (r : Realm) (source : Operand) (fn : Value) : Bool :=
  match source with
  | .ref ⟨.binding _ n,_⟩ | .ref ⟨.unresolved n,_⟩ =>
    n == lit "eval" && fn.sameValue (.object r.evalFunction)
  | _ => false

theorem direct_iff :
    direct r source fn = true ↔
      (∃ ref, source = .ref ref ∧ ref.isProperty = false ∧
        (match ref.base with
         | .binding _ n | .unresolved n => n = lit "eval"
         | _ => False)) ∧ fn = .object r.evalFunction := by
  rcases source with v|⟨(_|_|_),s⟩ <;> simp [direct,Reference.isProperty,Value.sameValue,Subtype.ext_iff]

/-- The direct-eval command is not a placeholder for an arbitrary
outcome. Its exact body and all its heap effects come from the dispatch. -/
def command (δ : Dispatch) (r : Realm) (arg : Value) (strict : Bool) : Effect Value :=
  fun h final out => ∃ body, δ.eval r arg strict = some body ∧ Runs δ h body final out

private def commandResponse (δ : Dispatch) : {α : Type} → Command α → Effect α
  | _,.directEval r v strict => command δ r v strict
  | _,_ => fun _ _ _ => True

private theorem response {cmd : Command α} (execute : Executes δ h cmd final result) :
    commandResponse δ cmd h final result := by
  cases execute <;> try exact True.intro
  case directEval defined run => exact ⟨_,defined,run⟩

theorem run_command (r : Realm) (v : Value) (strict : Bool) :
    run δ (Program.issue (.directEval r v strict)) = command δ r v strict := by
  funext h final out
  apply propext
  constructor
  · intro ok
    cases ok with
    | step cmd ret =>
      cases ret
      exact response cmd
  · rintro ⟨_,body,run⟩
    exact .step (.directEval body run) .done

theorem command_ecma (initial : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sortPolicy : Option Sort.Policy) (v : Value) :
    let dispatch := ecmaDispatch initial opts host sortPolicy
    command dispatch r v strict = run dispatch (performEval r v strict true opts) := by
  intro dispatch
  funext h final out
  simp only [command,dispatch,DynamicAudit.direct_dispatch,Option.some.injEq,run]
  apply propext
  exact ⟨fun ⟨_,eq,body⟩ => eq ▸ body,fun body => ⟨_,rfl,body⟩⟩

def directArgs (δ : Dispatch) (r : Realm) (strict : Bool) : List Value → Effect Value
  | [] => success .undefined
  | arg :: _ => command δ r arg strict

def ordinary (δ : Dispatch) (fn : Value) (source : Operand) (args : Arguments)
    (tail : Bool) : Effect Value :=
  followed (receiver source) fun recv =>
  followed (run δ args) fun actual =>
  followed (slot Cell.callable fn) fun ok =>
    if ok then followed (if tail then releaseFrame else success ()) fun _ =>
      dispatchCall δ fn recv actual
    else ReferenceRecords.failure .typeError

def after (δ : Dispatch) (r : Realm) (strict tail : Bool) (args : Arguments)
    (source : Operand) (fn : Value) : Effect Value :=
  if direct r source fn then followed (run δ args) (directArgs δ r strict)
  else ordinary δ fn source args tail

def call (δ : Dispatch) (r : Realm) (strict tail : Bool) (callee : Evaluation)
    (args : Arguments) : Effect Value :=
  followed (run δ callee) fun source =>
  followed (valueOf δ r source) fun fn => after δ r strict tail args source fn

/-- The continuation in Syntax.callExpr. Keeping the pattern match on
the post-read operand makes the correspondence definitionally exact. -/
def resume (r : Realm) (strict tail : Bool) (args : Arguments)
    (read : Value × Operand) : Evaluation := do
  let (fn,source) := read
  if let .ref ⟨.binding _ name,_⟩ := source then
    if name == lit "eval" && fn == .object r.evalFunction then
      let arg :: _ ← args | return .value .undefined
      return .value (← Program.issue (.directEval r arg strict))
  return .value (← evaluateCall fn source args tail)

def evaluate (r : Realm) (strict tail : Bool) (callee : Evaluation) (args : Arguments) :
    Evaluation := do
  let pair ← readOperand r (← callee)
  resume r strict tail args pair

def target (r : Realm) (c : Config) (legacy : Bool) : Syntax.Target :=
  if (r.browser || legacy) && !c.strict then .webCompat else .invalid

def translated (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (items : List IR.Arg) : Syntax.Expr :=
  {code := .call x.code items c.strict tail, target := target r c legacy}

/-- The lowered call evaluates by `evaluate`. -/
theorem translated_eval (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (items : List IR.Arg) :
    (translated r c legacy tail x items).eval r =
      evaluate r c.strict tail (x.eval r) (argumentListEvaluation r (IR.Arg.denoteAll r items)) :=
  rfl

theorem callExpr (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (items : List IR.Arg) :
    Syntax.callExpr r c legacy tail x items = .ok (.expression (translated r c legacy tail x items)) :=
  rfl

private theorem ordinary_result (δ : Dispatch) (fn : Value) (source : Operand)
    (args : Arguments) (tail : Bool) :
    run δ (do return .value (← evaluateCall fn source args tail) : Evaluation) =
      valueResult (ordinary δ fn source args tail) := by
  simp only [Bind.bind,pure,run_bind,run_evaluateCall,run_done,valueResult,ordinary]

private theorem direct_result (δ : Dispatch) (r : Realm) (strict : Bool) (args : Arguments) :
    run δ (do
      let arg :: _ ← args | return .value .undefined
      return .value (← Program.issue (.directEval r arg strict)) : Evaluation) =
        valueResult (followed (run δ args) (directArgs δ r strict)) := by
  simp only [Bind.bind,pure,run_bind,valueResult,followed_assoc]
  congr 1
  funext actual
  cases actual <;> simp only [directArgs,followed_success,run_done,run_bind,run_command]

private theorem binding {id : EnvId} (read : Runs δ h (readOperand r (.ref ⟨.binding id name,s⟩))
    final (.ok (fn,post))) : post = .ref ⟨.binding id name,s⟩ := by
  change run δ _ _ _ _ at read
  rw [run_get] at read
  simp only [ReferenceRecords.get,followed_ok,success,Except.ok.injEq,Prod.mk.injEq] at read
  obtain ⟨_,_,_,_,_,rfl⟩ := read
  rfl

theorem resume_correct (read : Runs δ h (readOperand r source) final (.ok (fn,post))) :
    run δ (resume r strict tail args (fn,post)) =
      valueResult (after δ r strict tail args source fn) := by
  rcases source with v|⟨(n|⟨id,n⟩|⟨base,raw|priv,recv⟩),s⟩
  · cases read
    exact ordinary_result ..
  · cases read
  · rw [binding read]
    unfold resume after direct
    dsimp only
    have same : (fn == Value.object r.evalFunction) = fn.sameValue (.object r.evalFunction) := rfl
    rw [same]
    split
    · exact direct_result ..
    · exact ordinary_result ..
  · obtain ⟨_,_,_,_,_,_,_,rfl⟩ := get_ok.mp read
    have stable := receiver_stable read
    change run δ (do return .value (← evaluateCall fn _ args tail) : Evaluation) = _
    unfold evaluateCall
    rw [stable]
    exact ordinary_result ..
  · change run δ _ _ _ _ at read
    rw [run_get] at read
    simp only [ReferenceRecords.get,followed_ok,success,Except.ok.injEq,Prod.mk.injEq] at read
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := read
    exact ordinary_result ..

theorem run_evaluate (callee : Evaluation) :
    run δ (evaluate r strict tail callee args) =
      valueResult (call δ r strict tail callee args) := by
  simp only [evaluate,Bind.bind,run_bind,call,valueResult,valueOf,← run_get,
    followed_assoc,followed_success]
  congr 1
  funext source
  apply on_success
  rintro _ _ ⟨fn,post⟩ read
  exact resume_correct read

end Ecma262.Runtime.CallAudit
