import Ecma262.Runtime.Dynamic

namespace Checks.AsyncDynamic
open Ecma262 Ecma262.Runtime Ecma262.Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {r : Realm} {ctor target : ObjectId} {δ : Dispatch} {h h' : Heap}

theorem async_source :
    (dynamicGrammar true).source (lit "x,y") (lit "\nreturn await x(y)\n") =
      (lit "async function anonymous(x,y\n) {\nreturn await x(y)\n}").val := by decide +kernel

theorem absent_body :
    asyncFunctionConstructor r ctor none [] =
      createDynamicFunctionOfKind r ctor none true [] (.string JSString.empty) := rfl

theorem explicit_undefined (first : Value) :
    asyncFunctionConstructor r ctor (some target) [first,.undefined] =
      createDynamicFunctionOfKind r ctor (some target) true [first] .undefined := rfl

theorem call_same_as_new (args : List Value) :
    asyncFunctionConstructor r ctor none args =
      asyncFunctionConstructor r ctor (some ctor) args := rfl

theorem async_goals :
    (dynamicGrammar true).parameterFlags = [.off .Yield,.on .Await] ∧
    (dynamicGrammar true).bodyGoal = .AsyncFunctionBody ∧
    (dynamicGrammar true).bodyFlags = [] ∧
    (dynamicGrammar true).expressionGoal = .AsyncFunctionExpression ∧
    (dynamicGrammar true).fallback r = r.asyncFunctionProto :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def emptyParams (c : Config) : Parse c .FormalParameters [.off .Yield,.on .Await] [] := by
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],[],.always⟩)
    (.head _) (by simp) .done rfl .done

def emptyBody (c : Config) : Parse c .AsyncFunctionBody [] [] := by
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

theorem empty_params_parse (cfg : Config) :
    ASI.RefinedText cfg .FormalParameters (dynamicGrammar true).parameterFlags []
      (root (emptyParams cfg)) :=
  .parsed (.eof (.inl rfl)) (emptyParams cfg) .finish ⟨.unchanged,rfl⟩

theorem body_wrapper (cfg : Config) :
    ScriptSyntax.translateBody r cfg {} (root (emptyBody cfg)) =
      .ok (.body {code := .empty}) := by rfl

theorem async_parameter_await (cfg : Config) :
    (match root (emptyParams cfg) with
     | .production _ _ env _ => env .Await && !env .Yield
     | _ => false) = true := rfl

def request (r : Realm) : Compilation :=
  ⟨r,[lit "x",lit "y"],lit "return await x(y)",
    lit "async function anonymous(x,y\n) {\nreturn await x(y)\n}",.function,
    [.string (lit "x"),.string (lit "y")],.string (lit "return await x(y)")⟩

theorem check_host_before_parse {e : Abrupt}
    (denied : Runs δ h (δ.host.ensureCompile (request r)) h' (.error e))
    (valid : Host.normalOrThrow (α := Unit) (.error e) = true) :
    Runs δ h (asyncFunctionConstructor r ctor (some target)
      [.string (lit "x"),.string (lit "y"),.string (lit "return await x(y)")]) h' (.error e) := by
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  exact .step (.ensureCompile denied valid) .done

theorem no_parameters_but_invalid_body
    (permitted : δ.host.ensureCompile = fun _ => pure ())
    (bad : cannotParse {annexB := r.browser} .AsyncFunctionBody []
      (UTF16.stringToCodePoints (lit "\n(\n"))) :
    Runs δ h (asyncFunctionConstructor r ctor none [.string (lit "(")])
      h (.error (.fault .syntaxError)) := by
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (h' := h) (response := .ok ()) (.ensureCompile ?_ rfl) ?_
  · rw [permitted]
    exact .done
  · exact .step (.parse (empty_params_parse _)) (.step (.rejected bad) .done)

theorem argument_reference (ts : Stream) (env : Env) (name : Node) :
    let ref := Node.production .IdentifierReference ts env [.production .Identifier ts env [name]]
    containsArguments ref = (identifierStringValue ref == some (lit "arguments")) := rfl

theorem nested_functions_block_arguments (ts : Stream) (env : Env) (children : List Node) :
    containsArguments (.production .AsyncFunctionDeclaration ts env children) = false ∧
    containsArguments (.production .AsyncFunctionExpression ts env children) = false ∧
    containsArguments (.production .GeneratorExpression ts env children) = false ∧
    containsArguments (.production .AsyncGeneratorDeclaration ts env children) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem arrow_keeps_arguments (ts : Stream) (env : Env) (params body : Node) :
    containsArguments (.production .AsyncArrowFunction ts env [params,.terminal [],body]) =
      (containsArguments params || containsArguments body) := by
  simp [containsArguments,Node.fold,Node.foldChildren,Contains.ordinaryOrGenerator]

theorem async_method_only_name (ts : Stream) (env : Env) (name args body : List Node) :
    let computed := Node.production .ClassElementName ts env name
    let method := Node.production .AsyncMethod ts env
      [.terminal [],computed,.terminal [],.production .UniqueFormalParameters ts env args,
       .terminal [],.terminal [],.production .AsyncFunctionBody ts env body,.terminal []]
    containsArguments (.production .MethodDefinition ts env [method]) =
      containsArguments computed := by
  simp [containsArguments,Node.fold,Node.foldChildren,Node.children,Node.symbol]

def awaitToken : Token := ⟨[97,119,97,105,116],false,[]⟩

/-- The generated grammar permits the token in BindingIdentifier. The
parameterized early error is what rejects it in an async parameter list. -/
def awaitParam (c : Config) (asynchronous : Bool) :
    Parse c .FormalParameters (dynamicGrammar asynchronous).parameterFlags [awaitToken] := by
  refine Derivation.call (part := [awaitToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [awaitToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [awaitToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [awaitToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [awaitToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [awaitToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word (t := awaitToken) rfl .done) rfl (.skip .done)

theorem await_reserved_for_async (browser : Bool) :
    let cfg : Config := {annexB := browser}
    checkTranslation (ScriptSyntax.translateBody r cfg {} (root (awaitParam cfg true))) =
      .raise .syntaxError ∧
    checkTranslation (ScriptSyntax.translateBody r cfg {} (root (awaitParam cfg false))) =
      .done () := by
  exact ⟨rfl,rfl⟩

def emptySource : JSString := lit "async function anonymous(\n) {\n\n}"

/-- After the three parses and the early-error check, the last effect is
naming the function. The async case never runs MakeConstructor. -/
theorem empty_constructor {expr : Node} {proto fn : ObjectId} {allocated named : Heap}
    (permitted : δ.host.ensureCompile = fun _ => pure ())
    (parsedBody : ASI.RefinedText {annexB := r.browser} .AsyncFunctionBody [] [10,10]
      (root (emptyBody {annexB := r.browser})))
    (parsedExpr : ASI.RefinedText {annexB := r.browser} .AsyncFunctionExpression []
      (UTF16.stringToCodePoints emptySource) expr)
    (sourceValid : checkSourceResult (SourceCode.checkTree {annexB := r.browser} (sourceFeatures r {}) expr) = .done ())
    (early : checkTranslation (ScriptSyntax.translateBody r {annexB := r.browser} {} expr) =
      .done ())
    (literals : Runs δ h (validateLiterals r.browser expr) h (.ok ()))
    (valid : allPrivateIdentifiersValid expr [] = true)
    (inherited : Runs δ h (getPrototypeFromConstructor r target Realm.asyncFunctionProto) h' (.ok proto))
    (created : Runs δ h' (ordinaryFunctionCreate proto (UTF16.stringToCodePoints emptySource)
      (root (emptyParams {annexB := r.browser})) (root (emptyBody {annexB := r.browser}))
      false false r.globalEnv none true) allocated (.ok fn))
    (renamed : Runs δ allocated (setFunctionName fn (.inl (key "anonymous"))) named (.ok ())) :
    Runs δ h (asyncFunctionConstructor r ctor (some target) []) named (.ok fn) := by
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (h' := h) (response := .ok ()) (.ensureCompile ?_ rfl) ?_
  · rw [permitted]
    exact .done
  refine .step (.parse (empty_params_parse _)) (.step (.parse parsedBody) (.step (.parse parsedExpr) ?_))
  simp only [Program.bind, bind, pure, Program.done]
  simp only [parsedExpr.ready,↓reduceIte,Program.bind_assoc]
  apply Runs.bind_normal literals
  simp only [Program.bind,Program.done,sourceValid,early,valid,↓reduceIte]
  apply Runs.bind_normal inherited
  apply Runs.bind_normal created
  apply Runs.bind_normal renamed
  exact .done

end Checks.AsyncDynamic
