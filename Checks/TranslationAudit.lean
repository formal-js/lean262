import Ecma262.Runtime.FunctionExecution
import Checks.Expression
import Checks.ParameterErrors
import Checks.Refinement

namespace Checks.TranslationAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Checks.Refinement (asyncToken lp rp)
open Checks.ParameterErrors (left right emptyPattern)
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

def arrow : Token := {text := [61,62]}
def semi : Token := {text := [59]}
def headSpan := [asyncToken,lp,left,right,rp]
def arrowSpan := headSpan ++ [arrow,left,right]
def tokens := arrowSpan ++ [semi]

open Checks.ASI.SourceCheck (letter longer) in
def asyncName : Checks.ASI.SourceCheck.Name asyncToken.text :=
  longer (longer (longer (longer (letter 97 rfl) 115 rfl) 121 rfl) 110 rfl) 99 rfl

def cover : Checks.ParameterErrors.MatchNT .CoverCallExpressionAndAsyncArrowHead headSpan := by
  intro ρ args rest out body next
  refine Derivation.call (part := headSpan) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [asyncToken]) (ts := lp::left::right::rp::rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := [asyncToken]) (ts := lp::left::right::rp::rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
    prefixRule [asyncToken] leaving (lp::left::right::rp::rest)
    refine Derivation.call (part := [asyncToken]) (ts := lp::left::right::rp::rest)
      (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp) ?_ rfl .done
    exact .token (t := asyncToken) (asyncName .done) .done
  · refine Derivation.call (part := [lp,left,right,rp]) (ts := rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word (t := lp) rfl ?_) rfl .done
    refine Derivation.call (part := [left,right]) (ts := rp::rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.skip (.word (t := rp) rfl .done))
    iterate 19 prefixRule [left,right] leaving (rp::rest)
    refine Derivation.call (part := [left,right]) (ts := rp::rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
    prefixRule [left,right] leaving (rp::rest)
    exact .word (t := left) rfl (.word (t := right) rfl .done)

/-- The primary grammar sees a call with an object literal. -/
def raw : Parse {} .Script [] tokens := by
  firstRule tokens
  refine .take ?_
  iterate 3 firstRule tokens
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  firstRule tokens
  refine .look rfl ?_
  refine Derivation.call (part := arrowSpan) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  refine Derivation.call (part := arrowSpan) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := arrowSpan) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine cover (rest := [arrow,left,right,semi]) (.noLT rfl (.word (t := arrow) rfl ?_))
  refine Derivation.call (part := [left,right]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := left) rfl ?_) rfl .done
  refine Derivation.call (part := []) (ts := [right,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := right) rfl .done)
  iterate 2 prefixRule [] leaving [right,semi]
  exact .skip .done

/-- The supplemental grammar sees an object binding pattern instead. -/
def asyncHead : Parse {} .AsyncArrowHead [] headSpan := by
  firstRule headSpan
  refine .word (t := asyncToken) rfl (.noLT rfl ?_)
  firstRule [lp,left,right,rp]
  refine .word (t := lp) rfl ?_
  refine Derivation.call (part := [left,right]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  refine Derivation.call (part := [left,right]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule [left,right] leaving [rp]
  exact emptyPattern (rest := [rp]) .done

def resolved : Node :=
  (root raw).fold fun n cs =>
    match n with
    | .production .CoverCallExpressionAndAsyncArrowHead .. => root asyncHead
    | .production nt ts env _ => .production nt ts env cs
    | _ => n

theorem resolution : FullyRefines {} (root raw) resolved := by
  refine ⟨?_,rfl⟩
  iterate 5 refine .production (.cons ?_ .nil)
  refine .production (.cons ?_ (.cons .unchanged .nil))
  iterate 2 refine .production (.cons ?_ .nil)
  exact .asyncArrow _ rfl rfl asyncHead .unchanged .unchanged

def arrowTree := Nat.repeat (fun n : Node => n.children.headD n) 8 resolved
def formals := (root asyncHead).children[1]?.getD (root asyncHead)
def concise := arrowTree.children[2]?.getD arrowTree

theorem stages (r : Realm) (id : Nat) :
    SourceCode.check .script {} resolved = .ok () ∧
    (ScriptSyntax.evaluateRefined r {} id raw resolved resolution.refines).toOption.isSome = true :=
  ⟨rfl,rfl⟩

def closure (path : List Nat) : OrdinaryFunctionSyntax :=
  ⟨sourceText arrowSpan,formals,concise,false,true,path,{}⟩

theorem translated (r : Realm) (path : List Nat) :
    ScriptSyntax.translateBody r {} {} arrowTree path =
      .ok (.expr (ScriptSyntax.arrowExpression (closure path))) := by rfl

theorem parameter_source (path : List Nat) :
    (closure path).source = [97,115,121,110,99,40,123,125,41,61,62,123,125] ∧
    (closure path).params.symbol = some .ArrowFormalParameters ∧
    sourceText (closure path).params.span = [40,123,125,41] ∧
    expectedArgumentCount (closure path).params = 1 := ⟨rfl,rfl,rfl,rfl⟩

def slots (scope : EnvId) : FunctionSlots :=
  {asynchronous := true, sourceText := sourceText arrowSpan, params := formals,
   code := concise, strict := false,thisMode := .lexical, scope,privateEnv := none,origin := none}

theorem compiled (r : Realm) (scope : EnvId) :
    compileFunction r (slots scope) {} =
      .ok ⟨[.pattern (.object false [] none) none false],
        {run := emptyStatement}⟩ := by rfl


/-- The slots that must be allocated by the translated arrow inherit its
lexical and private environments and identify its exact template site. -/
def arrowCell (h : Heap) (ctx : ExecutionContext) (scope : EnvId) (path : List Nat) : Cell :=
  {base := Ordinary.create (some ctx.realm.asyncFunctionProto),
   realm := some ctx.realm, callable := true,
   flavor := .function {slots scope with
     site := ⟨ctx.templateRoot,path⟩, privateEnv := ctx.privateEnv,
     origin := getActiveScriptOrModule h.contexts}}

/-- Connect the generated parse to allocation of a non-constructible
async function. The two remaining operations define length and name. -/
theorem allocate {δ : Dispatch} {h h₁ h₂ : Heap} {ctx : ExecutionContext}
    {scope : EnvId} {fn : ObjectId} {path : List Nat}
    (top : h.contexts.head? = some ctx) (env : ctx.lexical = some scope)
    (fresh : h.objects fn = none)
    (length : Executes δ (h.set fn (arrowCell h ctx scope path))
      (.invoke fn (.defineOwn lengthKey
        ⟨.data (some (.number (Number.ofInt 1))) (some false),some false,some true⟩)) h₁ (.ok true))
    (name : Runs δ h₁ (setFunctionName fn (.inl (.str JSString.empty))) h₂ (.ok ())) :
    ∃ e, ScriptSyntax.translateBody ctx.realm {} {} arrowTree path = .ok (.expr e) ∧
      Runs δ h (e.eval ctx.realm) h₂ (.ok (.value (.object fn))) := by
  refine ⟨_,translated _ _,?_⟩
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,env]
  refine .step .resolve (.step .contexts ?_)
  simp only [Program.bind,top]
  refine .step .resolve (.step .contexts (.step (.alloc fresh) (.step length ?_)))
  change Runs δ h₁ ((do
      setFunctionName fn (.inl (.str JSString.empty))
      pure (Value.object fn) : Program Value).bind (fun v => pure (Operand.value v))) h₂ _
  exact Runs.bind_normal (Runs.bind_normal name .done) .done

end Checks.TranslationAudit
