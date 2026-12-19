import Ecma262.Grammar.SourceCode
import Ecma262.Runtime.FunctionExecution
import Ecma262.Runtime.DynamicGenerator
import Checks.Classes
import Checks.Contains
import Checks.Generators
import Checks.Modules
import Checks.Refinement

namespace Checks.SourceCode
open Ecma262 Ecma262.Grammar Ecma262.Grammar.SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem module_source :
    Accepted .module {} [] (root (Checks.Modules.emptyParse (Entry.module.config {}))) := by
  refine ⟨?_,rfl,rfl,?_⟩
  · exact .parsed (marks := []) (.eof (.inl rfl)) (Checks.Modules.emptyParse _) .finish
      ⟨.unchanged,rfl⟩
  · exact fun _ h => False.elim (List.not_mem_nil h)

open Checks.ASI Checks.ASI.SourceCheck in
theorem script_source :
    Accepted .script {} debuggerToken.text (ASI.restoreSpans [false,true] (root script)) := by
  refine ⟨Checks.Refinement.source_refined,rfl,rfl,?_⟩
  iterate 5
    change ∀ p ∈ [_], p
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
  change ∀ p ∈ [(∀ q ∈ ([] : List Prop), q),(∀ q ∈ ([] : List Prop), q)], p
  simp

open Checks.Contains

theorem mixed_modes :
    locate .script (prod .Script []) [] = some ⟨some .global,false⟩ ∧
    locate .module (prod .Module []) [] = some ⟨some .module,true⟩ ∧
    locate (.eval false true) (prod .Script []) [] = some ⟨some .eval,false⟩ ∧
    locate (.eval true true) (prod .Script []) [] = some ⟨some .eval,true⟩ ∧
    locate (.dynamicFunction strictBody) (prod .FormalParameters []) [] =
      some ⟨some (.function []),true⟩ := ⟨rfl,rfl,rfl,rfl,rfl⟩

def fn (name params body : Node) := prod .FunctionDeclaration [
  lit "function",name,lit "(",params,lit ")",lit "{",body,lit "}"]

def emptyBody := prod .FunctionBody [prod .FunctionStatementList []]
def named := fn Checks.Generators.x Checks.Generators.dup strictBody

theorem function_boundaries :
    locate .script named [] = some ⟨none,false⟩ ∧
    locate .script named [1] = some ⟨some (.function []),true⟩ ∧
    locate .script named [3] = some ⟨some (.function []),true⟩ ∧
    locate .script named [6] = some ⟨some (.function []),true⟩ ∧
    locate .script named [7] = some ⟨none,false⟩ ∧
    locate .script named [8] = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem separate_sites :
    let pair := prod .StatementList [named,named]
    locate .script pair [0,1] = some ⟨some (.function [0]),true⟩ ∧
    locate .script pair [1,1] = some ⟨some (.function [1]),true⟩ := ⟨rfl,rfl⟩

theorem method_ownership :
    locate .script strictMethod [0] = some ⟨none,false⟩ ∧
    locate .script strictMethod [2] = some ⟨some (.function []),true⟩ ∧
    locate (.dynamicFunction emptyBody) strictMethod [0] = some ⟨some (.function []),false⟩ ∧
    locate (.dynamicFunction emptyBody) (prod .ObjectLiteral [strictMethod]) [0,5] =
      some ⟨some (.function [0]),true⟩ := ⟨rfl,rfl,rfl,rfl⟩

def localAsyncArrow := prod .AsyncArrowFunction [
  prod .AsyncArrowHead [lit "async",prod .ArrowFormalParameters [lit "(",
    prod .UniqueFormalParameters [prod .FormalParameters []],lit ")"]],
  lit "=>",prod .AsyncConciseBody [lit "{",prod .AsyncFunctionBody [strictBody],lit "}"]]

theorem strict_async_arrow :
    locate .script localAsyncArrow [0] = some ⟨none,false⟩ ∧
    locate .script localAsyncArrow [0,0] = some ⟨none,false⟩ ∧
    locate .script localAsyncArrow [0,1] = some ⟨some (.function []),true⟩ ∧
    locate .script localAsyncArrow [2] = some ⟨some (.function []),true⟩ ∧
    locate .module localAsyncArrow [0,0] = some ⟨none,true⟩ ∧
    allWithStrictness .script localAsyncArrow (fun mode n =>
      (n.symbol != some .AsyncArrowHead || !mode) &&
      (n.symbol != some .ArrowFormalParameters || mode) &&
      (n.text != [97,115,121,110,99] || !mode)) = true ∧
    checkFunction {} localAsyncArrow = .ok () := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem class_functions :
    let field := Checks.Classes.field Checks.Classes.proto (some (root metaProperty))
    let block := Checks.Classes.staticBlock []
    let cls := prod .ClassExpression [lit "class",field,block]
    locate .script cls [1,0] = some ⟨none,true⟩ ∧
    locate .script cls [1,1] = some ⟨some (.function [1]),true⟩ ∧
    locate .script cls [2,0,2] = some ⟨some (.function [2,0]),true⟩ :=
  ⟨rfl,rfl,rfl⟩

open Checks.Generators (dup initOne x escapedEval)

theorem function_errors :
    checkFunction {} (fn x dup emptyBody) = .ok () ∧
    checkFunction {strict := true} (fn x dup emptyBody) = .error .syntaxError ∧
    checkFunction {} named = .error .syntaxError ∧
    checkFunction {} (fn escapedEval (prod .FormalParameters []) strictBody) =
      .error .syntaxError ∧
    checkFunction {strict := true} (fn x initOne emptyBody) = .ok () ∧
    checkFunction {} (fn x initOne strictBody) = .error .syntaxError := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem checked_productions :
    checkTree {} {} (root Checks.Generators.anonymous) = .ok () ∧
    checkTree {strict := true,moduleGoal := true} {} (root Checks.Generators.defaultAsync) =
      .ok () := ⟨rfl,rfl⟩

def scriptOf (expr : Node) := prod .Script [prod .ScriptBody [Checks.Classes.exprStmt expr]]

theorem eval_new_target :
    checkTopLevel .script (scriptOf (root metaProperty)) = .error .syntaxError ∧
    checkTopLevel (.eval none) (scriptOf (root metaProperty)) = .error .syntaxError ∧
    checkTopLevel (.eval (some {})) (scriptOf (root metaProperty)) = .error .syntaxError ∧
    checkTopLevel (.eval (some {inFunction := true})) (scriptOf (root metaProperty)) =
      .ok () := ⟨rfl,rfl,rfl,rfl⟩

theorem eval_super :
    let method : EvalContext := {inFunction := true,inMethod := true}
    checkTopLevel .script (scriptOf superProp) = .error .syntaxError ∧
    checkTopLevel (.eval (some method)) (scriptOf superProp) = .ok () ∧
    checkTopLevel (.eval (some method)) (scriptOf Checks.Classes.direct) = .error .syntaxError ∧
    checkTopLevel (.eval (some {method with derivedConstructor := true}))
      (scriptOf Checks.Classes.direct) = .ok () := ⟨rfl,rfl,rfl,rfl⟩

theorem eval_field :
    let ctx : EvalContext := {inFunction := true,inMethod := true,classFieldInitializer := true}
    checkTopLevel (.eval (some ctx)) (scriptOf Checks.Classes.argRef) = .error .syntaxError ∧
    checkTopLevel (.eval (some {ctx with classFieldInitializer := false}))
      (scriptOf Checks.Classes.argRef) = .ok () := ⟨rfl,rfl⟩

theorem eval_private :
    checkTopLevel (.eval none) (scriptOf Checks.Classes.useX) = .error .syntaxError ∧
    checkTopLevel (.eval (some {})) (scriptOf Checks.Classes.useX) = .ok () := ⟨rfl,rfl⟩

section RuntimeProofs
open Ecma262.Runtime

def implementation : DynamicKind → DynamicGrammar
  | .normal => dynamicGrammar false
  | .generator => dynamicGeneratorGrammar false
  | .asynchronous => dynamicGrammar true
  | .asyncGenerator => dynamicGeneratorGrammar true

theorem dynamic_grammar (kind : DynamicKind) (params body : JSString) :
    let g := implementation kind
    g.parameterFlags = kind.parameterFlags ∧ g.bodyGoal = kind.bodyGoal ∧
    g.bodyFlags = kind.bodyFlags ∧ g.expressionGoal = kind.expressionGoal ∧
    g.source params body = kind.assemble params body := by
  cases kind <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (stack : ContextStack) (f : ObjectId) (cell : Cell) (receiver : Value) (args : List Value)

theorem host_dispatch (kind : cell.flavor = .hostExotic) (callable : cell.callable = true) :
    (ecmaDispatch r opts host).body stack f cell (.call receiver args) =
      (host.methods stack f cell (.call receiver args)).map HostLayer.checked := by
  simp [ecmaDispatch,runtimeDispatch,kind,Host.exoticBody,callable]

theorem builtin_dispatch (code : Builtin) (kind : cell.flavor = .builtin code) :
    (ecmaDispatch r opts host).body stack f cell (.call receiver args) =
      builtinBody f cell code (.call receiver args) opts := by
  simp [ecmaDispatch,runtimeDispatch,kind]

theorem source_dispatch (slots : FunctionSlots) (kind : cell.flavor = .function slots) :
    (ecmaDispatch r opts host).body stack f cell (.call receiver args) =
      functionBody ((stack.head?.map ExecutionContext.realm).getD r) opts f cell slots
        (.call receiver args) := by
  simp [ecmaDispatch,kind]

/-- For every implementation the caller receives exactly the outcome
and the heap effects of the selected body, including abrupt completion.
No program-visible result field is added by dispatch. -/
theorem common_call (δ : Dispatch) (h h' : Heap) (body : Program Value) (out : Outcome Value)
    (found : h.objects f = some cell) (callable : cell.callable = true)
    (dispatch : δ.body h.contexts f cell (.call receiver args) = some body)
    (ran : Runs δ h body h' out) :
    Runs δ h (call (.object f) receiver args) h' out := by
  refine .step (.read found) ?_
  simp only [Program.bind,callable]
  exact .step (.invoke found dispatch ran) .done

end RuntimeProofs

end Checks.SourceCode
