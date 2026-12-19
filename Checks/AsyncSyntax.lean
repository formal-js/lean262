import Ecma262.Runtime.FunctionExecution
import Checks.Arrow

namespace Checks.AsyncSyntax
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Checks.Arrow (lp rp lb rb)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def asyncTok : Token := ⟨[97,115,121,110,99],false,[]⟩
def funTok : Token := ⟨[102,117,110,99,116,105,111,110],false,[32]⟩
def ob : Token := ⟨[123],false,[]⟩
def src := [asyncTok,funTok,lp,ob,rb,rp,lb,rb]

/-- Check an async expression with a destructuring parameter against
the actual production sequence, including the Await flag in its body. -/
def actual : Parse {} .AsyncFunctionExpression [] src := by
  refine Derivation.call (part := src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := funTok) rfl (.skip (.word (t := lp) rfl ?_))))
  refine Derivation.call (part := [ob,rb]) (ts := [rp,lb,rb])
    (r := ⟨[],[.call .FormalParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
  · iterate 2 refine Derivation.call (part := [ob,rb]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [ob,rb]) (ts := [rp,lb,rb])
      (r := ⟨[],[.call .BindingPattern [.pass .Yield,.pass .Await],
        .opt (.call .Initializer [.on .In,.pass .Yield,.pass .Await])],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := [ob,rb]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.skip .done)
    refine Derivation.call (part := [ob,rb]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := ob) rfl (.word (t := rb) rfl .done)
  · refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
    iterate 2 refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .skip .done

def params := (root actual).children[3]?.getD (root actual)
def body := (root actual).children[6]?.getD (root actual)
def tree : OrdinaryFunctionSyntax := ⟨sourceText src,params,body,false,true,[],{}⟩

theorem async_expression (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root actual) =
      .ok (.expr (ScriptSyntax.functionExpression tree none)) := by rfl

theorem length_one : expectedArgumentCount params = 1 := by rfl

def slots (scope : EnvId) : FunctionSlots :=
  {asynchronous := true, sourceText := sourceText src, params, code := body, strict := false,
   thisMode := .global, scope, privateEnv := none, origin := none}

def patternCode : IR.Pattern := .object false [] none

theorem compile_destructuring (r : Realm) (scope : EnvId) :
    compileFunction r (slots scope) {} =
      .ok ⟨[.pattern patternCode none false],{run := emptyStatement}⟩ := by rfl

theorem null_fails_before_body (r : Realm) (env : EnvId)
    (δ : Dispatch) (h h₁ h₂ : Heap) (it next : IteratorRecord)
    (created : Runs δ h (createListIteratorRecord r [.null]) h₁ (.ok it))
    (first : Runs δ h₁ (Destructuring.stepValue r it) h₂ (.ok (next,.ok .null))) :
    Runs δ h (bindParameters r [.pattern patternCode none false] [.null] env false false)
      h₂ (.error (.fault .typeError)) := by
  unfold bindParameters
  apply Runs.bind_normal created
  simp only [initializeParameter,Parameter.isRest,Parameter.target,Parameter.initializer,
    IR.PatElement.denote,IR.Target.denote,IR.Code.rhsOpt,
    Destructuring.iteratorElement,Destructuring.prepare,Program.capture,Program.bind,Program.done,
    bind,pure,Bool.false_eq_true,↓reduceIte,List.forIn_cons,Program.bind_assoc]
  apply Runs.bind_normal first
  exact .done

theorem non_simple (r : Realm) :
    simpleParameters [.pattern patternCode none false] = false := rfl

def awaitTok : Token := ⟨[97,119,97,105,116],false,[]⟩
def falsity : Token := ⟨[102,97,108,115,101],false,[32]⟩

def awaited : Parse {} .UnaryExpression [.off .Yield,.on .Await] [awaitTok,falsity] := by
  refine Derivation.call (part := [awaitTok,falsity]) (ts := [])
    (r := ⟨[(.Await,true)],[.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.pass .Yield]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) ?_ ?_ rfl .done
  · intro p b h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  refine Derivation.call (part := [awaitTok,falsity]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := awaitTok) rfl ?_) rfl .done
  iterate 5 refine Derivation.call (part := [falsity]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := [])
    (r := ⟨[],[.call .Literal []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := [])
    (r := ⟨[],[.token .BooleanLiteral []],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .token (t := falsity) ?_ .done
  refine Derivation.call (part := input falsity.text) (ts := [])
    (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .chars (ps := falsity.text) (ts := []) rfl .done

theorem translated_await (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root awaited) =
      .ok (.expr {code := .await (.literal (.boolean false))}) := by rfl

theorem await_eval (r : Realm) :
    (IR.Code.await (.literal (.boolean false)) : IR.Code).denote r =
      (do return .value (← await r (.boolean false))) := by rfl

variable {δ : Dispatch} {h h' : Heap} {cap : PromiseCapability}

theorem failed_parameters_reject (r : Realm) (reason : Value) (task : Statement)
    (present : h.objects cap.reject = some f) (callable : f.callable)
    (call : Executes δ h (.invoke cap.reject (.call .undefined [reason])) h' (.ok answer)) :
    Runs δ h (startAsyncBody r cap (.fail (.thrown reason)) task) h' (.ok (.object cap.promise)) := by
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  exact .step call .done

theorem completed_expression (r : Realm) (value : Value) (ctx : ExecutionContext)
    (resolve : Executes δ {h with contexts := ctx :: more}
      (.invoke cap.resolve (.call .undefined [value])) h' (.ok answer)) :
    Runs δ {h with contexts := ctx :: more}
      (startAsyncBody r cap (.done ()) (.done (.returnValue value))) h' (.ok (.object cap.promise)) := by
  refine .step .contexts (.step .resolve ?_)
  exact .startAsync (.finish (result := .returnValue value) .done (.step resolve .done)) .done

/-- The suspended scope captures its original lexical environment,
but not the caller stack. -/
theorem suspend_in_scope (ctx : ExecutionContext) (env : EnvId) (i : Nat) :
    Suspends δ {h with contexts := ctx :: before}
      (withLexicalEnvironment env (Program.issue (.suspendAt i)))
      {h with contexts := {ctx with lexical := some env} :: before} (.awaitAt i)
      (finishLexicalScope ctx) := by
  exact .step .contexts (.step .resolve (.step .contexts (.step .replaceTop .here)))

theorem resumed_scope_restores_on_current_job (ctx : ExecutionContext) (env : EnvId)
    (answer : Outcome Value) (now : ContextStack) :
    Runs δ {h with contexts := {ctx with lexical := some env} :: now}
      (finishLexicalScope ctx answer) {h with contexts := ctx :: now} answer := by
  refine .step .contexts ?_
  simp only [Program.bind, BEq.rfl, ↓reduceIte]
  exact .step .replaceTop .done

theorem distinct_static_sites (root i j : Nat) (path : List Nat) (different : i ≠ j)
    (r : Realm) (o : ObjectId) (fresh : h.templates r.identity ⟨root,i::path⟩ = none) :
    ∃ next, Executes δ h (.cacheTemplate r ⟨root,i::path⟩ o) next (.ok ()) ∧
      next.templates r.identity ⟨root,j::path⟩ = h.templates r.identity ⟨root,j::path⟩ := by
  refine ⟨_,.cacheTemplate fresh,?_⟩
  simp [Ne.symm different]

end Checks.AsyncSyntax
