import Ecma262.Runtime.DynamicGenerator

namespace Checks.GeneratorCreate
open Ecma262 Ecma262.Grammar Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h h₁ h₂ h₃ h₄ h₅ : Heap} {r : Realm} {ctx : ExecutionContext}
  {tree : OrdinaryFunctionSyntax} {env outer : EnvId} {priv : Option PrivateEnv}
  {proto fn home ctor target : ObjectId} {asyncMode : Bool} {name : JSString}

def protoCell (realm : Realm) (a : Bool) : Cell :=
  {base := Ordinary.create (some (realm.generatorProto a))}

/-- The instance-specific prototype has no own constructor and is
installed on the function with precisely the generator attributes. -/
theorem install_prototype
    (fresh : h.objects proto = none)
    (installed : Executes δ (h.set proto (protoCell r asyncMode)) (.invoke fn
      (.defineOwn (key "prototype") ⟨.data (some (.object proto)) (some true),some false,some false⟩))
      h₁ (.ok true)) :
    Runs δ h (setGeneratorPrototype r fn asyncMode) h₁ (.ok ()) :=
  .step (.alloc fresh) (.step installed .done)

def closureCell (state : Heap) (context : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (scope : EnvId) (privateEnv : Option PrivateEnv) : Cell :=
  let slots : FunctionSlots := {
    site := ⟨context.templateRoot,t.path⟩, sourceText := t.source, params := t.params,
    code := t.body, sourceFlags := t.sourceFlags, strict := t.strict, asynchronous := t.asynchronous,
    thisMode := if t.strict then .strict else .global, scope, privateEnv,
    origin := getActiveScriptOrModule state.contexts}
  {base := Ordinary.create (some (context.realm.generatorFunctionProto t.asynchronous)),
   flavor := .function slots, callable := true, realm := some context.realm}

theorem closure_slots (top : h.contexts.head? = some ctx) (fresh : h.objects fn = none)
    (length : Executes δ (h.set fn (closureCell h ctx tree env priv))
      (.invoke fn (.defineOwn lengthKey
        ⟨.data (some (.number (Number.ofInt (expectedArgumentCount tree.params)))) (some false),
         some false,some true⟩)) h₁ (.ok true)) :
    Runs δ h (createGeneratorClosure ctx.realm tree env priv) h₁ (.ok fn) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  exact .step .resolve (.step .contexts (.step (.alloc fresh) (.step length .done)))

theorem non_constructible :
    (closureCell h ctx tree env priv).constructor = false ∧
    (closureCell h ctx tree env priv).callable = true := ⟨rfl,rfl⟩

theorem default_export (top : h.contexts.head? = some ctx)
    (created : Runs δ h (createGeneratorClosure ctx.realm tree env priv) h₁ (.ok fn))
    (named : Runs δ h₁ (setFunctionName fn (.inl (key "default"))) h₂ (.ok ()))
    (installed : Runs δ h₂ (setGeneratorPrototype ctx.realm fn tree.asynchronous) h₃ (.ok ())) :
    Runs δ h (instantiateGeneratorDeclaration tree none env priv) h₃ (.ok fn) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  apply Runs.bind_normal created
  apply Runs.bind_normal (h' := h₃) (a := ())
  · apply Runs.bind_normal named
    exact installed
  · exact .done

theorem inferred_name (keyName : Key ⊕ PrivateName)
    (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (created : Runs δ h (createGeneratorClosure ctx.realm tree env ctx.privateEnv) h₁ (.ok fn))
    (named : Runs δ h₁ (nameGeneratorClosure ctx.realm fn keyName tree.asynchronous) h₂ (.ok ())) :
    Runs δ h (instantiateGeneratorFunctionExpression tree none (some keyName)) h₂
      (.ok (.object fn)) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,scope]
  refine .step .resolve ?_
  apply Runs.bind_normal created
  apply Runs.bind_normal named
  exact .done

theorem recursion_scope (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some outer)
    (createdEnv : Runs δ h (newEnv (.declarative (.create (some outer)))) h₁ (.ok env))
    (bound : Runs δ h₁ (createBinding env name (.immutableBinding false)) h₂ (.ok ()))
    (created : Runs δ h₂ (createGeneratorClosure ctx.realm tree env ctx.privateEnv) h₃ (.ok fn))
    (named : Runs δ h₃
      (nameGeneratorClosure ctx.realm fn (.inl (.str name)) tree.asynchronous) h₄ (.ok ()))
    (initialized : Runs δ h₄ (initializeBinding env name (.object fn)) h₅ (.ok ())) :
    Runs δ h (instantiateGeneratorFunctionExpression tree (some name)) h₅ (.ok (.object fn)) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,scope]
  refine .step .resolve ?_
  apply Runs.bind_normal createdEnv
  apply Runs.bind_normal bound
  apply Runs.bind_normal created
  apply Runs.bind_normal named
  apply Runs.bind_normal initialized
  exact .done

theorem computed_key_failure (e : Abrupt) :
    defineObjectLiteralGeneratorMethod tree ⟨true,.fail e⟩ home = .fail e := rfl

theorem private_method (k : MethodName) (p : PrivateName) (enumerable : Bool)
    (computed : Runs δ h k.evaluate h₁ (.ok (.inr p)))
    (top : h₁.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (created : Runs δ h₁ (createGeneratorClosure ctx.realm tree env ctx.privateEnv) h₂ (.ok fn))
    (method : Runs δ h₂ (makeMethod fn home) h₃ (.ok ()))
    (named : Runs δ h₃ (nameGeneratorClosure ctx.realm fn (.inr p) tree.asynchronous) h₄ (.ok ())) :
    Runs δ h (generatorMethodDefinitionEvaluation tree k home enumerable)
      h₄ (.ok (some (p,.method (.object fn)))) := by
  apply Runs.bind_normal computed
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,scope]
  refine .step .resolve ?_
  apply Runs.bind_normal created
  apply Runs.bind_normal method
  apply Runs.bind_normal named
  exact .done

theorem public_method (k : MethodName) (resolved : Key) (enumerable : Bool)
    (computed : Runs δ h k.evaluate h₁ (.ok (.inl resolved)))
    (top : h₁.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (created : Runs δ h₁ (createGeneratorClosure ctx.realm tree env ctx.privateEnv) h₂ (.ok fn))
    (method : Runs δ h₂ (makeMethod fn home) h₃ (.ok ()))
    (named : Runs δ h₃
      (nameGeneratorClosure ctx.realm fn (.inl resolved) tree.asynchronous) h₄ (.ok ()))
    (defined : Executes δ h₄ (.invoke home (.defineOwn resolved
      ⟨.data (some (.object fn)) (some true),some enumerable,some true⟩)) h₅ (.ok true)) :
    Runs δ h (generatorMethodDefinitionEvaluation tree k home enumerable)
      h₅ (.ok none) := by
  apply Runs.bind_normal computed
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,scope]
  refine .step .resolve ?_
  apply Runs.bind_normal created
  apply Runs.bind_normal method
  apply Runs.bind_normal named
  exact .step defined .done

theorem grammar_goals :
    (dynamicGeneratorGrammar false).parameterFlags = [.on .Yield,.off .Await] ∧
    (dynamicGeneratorGrammar true).parameterFlags = [.on .Yield,.on .Await] ∧
    (dynamicGeneratorGrammar false).bodyGoal = .GeneratorBody ∧
    (dynamicGeneratorGrammar true).bodyGoal = .AsyncGeneratorBody ∧
    (dynamicGeneratorGrammar false).bodyFlags = [] ∧
    (dynamicGeneratorGrammar true).bodyFlags = [] ∧
    (dynamicGeneratorGrammar false).expressionGoal = .GeneratorExpression ∧
    (dynamicGeneratorGrammar true).expressionGoal = .AsyncGeneratorExpression :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fallback_realm (targetRealm : Realm) (a : Bool) :
    (dynamicGeneratorGrammar a).fallback targetRealm = targetRealm.generatorFunctionProto a := by
  cases a <;> rfl

theorem exact_source :
    (dynamicGeneratorGrammar false).source (lit "x,y") (lit "\nyield* x(y)\n") =
      (lit "function* anonymous(x,y\n) {\nyield* x(y)\n}").val ∧
    (dynamicGeneratorGrammar true).source (lit "x") (lit "\nyield await x\n") =
      (lit "async function* anonymous(x\n) {\nyield await x\n}").val := ⟨rfl,rfl⟩

theorem empty_constructor :
    generatorFunctionConstructor r ctor none asyncMode [] =
      createDynamicGenerator r ctor none asyncMode [] (.string JSString.empty) := rfl

theorem explicit_undefined (x : Value) :
    generatorFunctionConstructor r ctor (some target) asyncMode [x,.undefined] =
      createDynamicGenerator r ctor (some target) asyncMode [x] .undefined := rfl

theorem call_same_as_new (args : List Value) :
    generatorFunctionConstructor r ctor none asyncMode args =
      generatorFunctionConstructor r ctor (some ctor) asyncMode args := rfl

def compileRequest (r : Realm) : Compilation :=
  ⟨r,[lit "x",lit "y"],lit "yield await x(y)",
    lit "async function* anonymous(x,y\n) {\nyield await x(y)\n}",.function,
    [.string (lit "x"),.string (lit "y")],.string (lit "yield await x(y)")⟩

theorem ensure_before_parsing {e : Abrupt}
    (denied : Runs δ h (δ.host.ensureCompile (compileRequest r)) h₁ (.error e))
    (valid : Host.normalOrThrow (α := Unit) (.error e) = true) :
    Runs δ h (generatorFunctionConstructor r ctor (some target) true
      [.string (lit "x"),.string (lit "y"),.string (lit "yield await x(y)")]) h₁ (.error e) := by
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  exact .step (.ensureCompile denied valid) .done

def emptyParameters (cfg : Config) (a : Bool) :
    Parse cfg .FormalParameters (dynamicGeneratorGrammar a).parameterFlags [] :=
  Derivation.call (part := []) (ts := []) (r := ⟨[],[],.always⟩)
    (.head _) (by simp) .done rfl .done

theorem empty_parameters_parse (cfg : Config) (a : Bool) :
    ASI.RefinedText cfg .FormalParameters (dynamicGeneratorGrammar a).parameterFlags []
      (root (emptyParameters cfg a)) :=
  .parsed (.eof (.inl rfl)) (emptyParameters cfg a) .finish ⟨.unchanged,rfl⟩

theorem invalid_body (permitted : δ.host.ensureCompile = fun _ => pure ())
    (bad : cannotParse {annexB := r.browser} .GeneratorBody []
      (UTF16.stringToCodePoints (lit "\n(\n"))) :
    Runs δ h (generatorFunctionConstructor r ctor none false [.string (lit "(")])
      h (.error (.fault .syntaxError)) := by
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (h' := h) (response := .ok ()) (.ensureCompile ?_ rfl) ?_
  · rw [permitted]
    exact .done
  · exact .step (.parse (empty_parameters_parse _ false)) (.step (.rejected bad) .done)

theorem foreign_new_target (source : JSString) (params body : Node) (foreign : Realm)
    (cell : Cell) (live : h₁.objects target = some {cell with realm := some foreign})
    (read : Executes δ h (.invoke target (.get (key "prototype") (.object target))) h₁
      (.ok .undefined))
    (create : Runs δ h₁ (ordinaryFunctionCreate (foreign.generatorFunctionProto asyncMode)
       (UTF16.stringToCodePoints source) params body (hasUseStrictDirective body)
       false r.globalEnv none asyncMode) h₂ (.ok fn))
    (named : Runs δ h₂ (nameGeneratorClosure r fn (.inl (key "anonymous")) asyncMode)
      h₃ (.ok ())) :
    Runs δ h (instantiateDynamicGenerator r target asyncMode source params body) h₃ (.ok fn) := by
  have lookup : Runs δ h
      (getPrototypeFromConstructor r target (dynamicGeneratorGrammar asyncMode).fallback) h₁
      (.ok (foreign.generatorFunctionProto asyncMode)) := by
    refine .step read (.loop (response := .ok foreign) (.stop (.step (.read live) .done)) ?_)
    cases asyncMode <;> exact .done
  apply Runs.bind_normal lookup
  apply Runs.bind_normal create
  apply Runs.bind_normal named
  exact .done

theorem new_target_abrupt (source : JSString) (params body : Node) (e : Abrupt)
    (read : Executes δ h (.invoke target (.get (key "prototype") (.object target))) h₁
      (.error e)) :
    Runs δ h (instantiateDynamicGenerator r target asyncMode source params body) h₁
      (.error e) :=
  .step read .done

def reservedToken (a : Bool) : Token :=
  if a then {text := [97,119,97,105,116]} else {text := [121,105,101,108,100]}

def singleParameter (cfg : Config) (asyncGoal awaitWord : Bool) :
    Parse cfg .FormalParameters (dynamicGeneratorGrammar asyncGoal).parameterFlags
      [reservedToken awaitWord] := by
  refine Derivation.call (part := [reservedToken awaitWord]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [reservedToken awaitWord]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [reservedToken awaitWord]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [reservedToken awaitWord]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [reservedToken awaitWord]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  cases awaitWord
  · exact Derivation.call (part := [reservedToken false]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := reservedToken false) rfl .done) rfl (.skip .done)
  · exact Derivation.call (part := [reservedToken true]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) (.word (t := reservedToken true) rfl .done) rfl
      (.skip .done)

theorem parameter_early_errors (browser : Bool) :
    let cfg : Config := {annexB := browser}
    let validated := fun a b => checkTranslation
      (ScriptSyntax.translateBody r cfg {} (root (singleParameter cfg a b)))
    validated false false = .raise .syntaxError ∧ validated true false = .raise .syntaxError ∧
    validated false true = .done () ∧ validated true true = .raise .syntaxError :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem prototype_shape :
    (protoCell r asyncMode).base.prototype = some (r.generatorProto asyncMode) ∧
    (protoCell r asyncMode).base.own (key "constructor") = none ∧
    (protoCell r asyncMode).base.extensible = true := ⟨rfl,rfl,rfl⟩

theorem host_supplied_code (p b : ObjectId) (e : Abrupt)
    (paramText : δ.host.codeForEval h p = some (lit "x"))
    (bodyText : δ.host.codeForEval h b = some (lit "yield x"))
    (denied : Runs δ h (δ.host.ensureCompile
      ⟨r,[lit "x"],lit "yield x",lit "function* anonymous(x\n) {\nyield x\n}",.function,
       [.object p],.object b⟩) h₁ (.error e))
    (valid : Host.normalOrThrow (α := Unit) (.error e) = true) :
    Runs δ h (generatorFunctionConstructor r ctor none false [.object p,.object b])
      h₁ (.error e) := by
  refine .step .codeForEval ?_
  simp only [paramText]
  refine .step .codeForEval ?_
  simp only [bodyText]
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  refine .step (.string (by decide)) ?_
  exact .step (.ensureCompile denied valid) .done

end Checks.GeneratorCreate
