module

public import Ecma262.Runtime.Dynamic
public import Ecma262.Runtime.GeneratorCreate
public import Ecma262.Grammar.Generators

@[expose] public section

namespace Ecma262.Runtime
open Grammar

/-- The grammar arguments on FormalParameters differ for the two
constructors. Each body goal is itself an unparameterized production
whose FunctionBody child carries the Yield and Await flags. -/
def dynamicGeneratorGrammar (asynchronous : Bool) : DynamicGrammar :=
  if asynchronous then
    ⟨lit "async function*", [.on .Yield,.on .Await], .AsyncGeneratorBody, [],
      .AsyncGeneratorExpression, fun r => r.generatorFunctionProto true⟩
  else
    ⟨lit "function*", [.on .Yield,.off .Await], .GeneratorBody, [],
      .GeneratorExpression, fun r => r.generatorFunctionProto false⟩

/-- The fallback function prototype is selected in NewTarget's realm.
The function's global environment and the parent of the fresh object
that becomes its prototype property come from the current realm. -/
def instantiateDynamicGenerator (r : Realm) (target : ObjectId) (asynchronous : Bool)
    (source : JSString) (params body : Node) : Program ObjectId := do
  let grammar := dynamicGeneratorGrammar asynchronous
  let strict := hasUseStrictDirective body
  let proto ← getPrototypeFromConstructor r target grammar.fallback
  let fn ← ordinaryFunctionCreate proto (UTF16.stringToCodePoints source) params body
    strict false r.globalEnv none asynchronous
  nameGeneratorClosure r fn (.inl (key "anonymous")) asynchronous
  return fn

/-- CreateDynamicFunction for ~generator~ and ~async-generator~. Each
source fragment is parsed independently. The full expression also checks
rules involving both fragments. It supplies no replacement for the two
independent parse nodes stored in the function. -/
def createDynamicGenerator (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (asynchronous : Bool) (paramArgs : List Value) (bodyArg : Value)
    (opts : ScriptSyntax.Options := {}) : Program ObjectId := do
  let grammar := dynamicGeneratorGrammar asynchronous
  let paramStrings ← paramArgs.mapM (dynamicString r)
  let bodyString ← dynamicString r bodyArg
  let joined ← buildString (List.intercalate [44] (paramStrings.map Subtype.val))
  let bodyParse ← buildString ([10] ++ bodyString.val ++ [10])
  let source ← buildString (grammar.source joined bodyParse)
  Program.issue (.ensureCompile ⟨r,paramStrings,bodyString,source,.function,paramArgs,bodyArg⟩)
  let cfg : Config := {annexB := r.browser}
  let params ← parseGoal cfg .FormalParameters grammar.parameterFlags joined
  checkSourceResult (SourceCode.checkParameterFragment (sourceFeatures r opts) params)
  checkTranslation (ScriptSyntax.translateBody r cfg opts params)
  let body ← parseGoal cfg grammar.bodyGoal grammar.bodyFlags bodyParse
  let strict := hasUseStrictDirective body
  checkSourceResult (SourceCode.checkTree {cfg with strict} (sourceFeatures r opts) body)
  unless validLabelsFor {cfg with strict} body do return ← .raise .syntaxError
  checkTranslation (ScriptSyntax.translateBody r {cfg with strict} opts body)
  let expr ← parseGoal cfg grammar.expressionGoal [] source
  -- The third ParseText checks the complete expression in its own
  -- context. checkFunction traverses generators at their actual mode.
  checkSourceResult (SourceCode.checkTree cfg (sourceFeatures r opts) expr)
  unless allPrivateIdentifiersValid expr [] do return ← .raise .syntaxError
  checkTranslation (ScriptSyntax.translateBody r cfg opts expr)
  instantiateDynamicGenerator r (nt.getD ctor) asynchronous source params body

def generatorFunctionConstructor (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (asynchronous : Bool) (args : List Value) (opts : ScriptSyntax.Options := {}) : Program ObjectId :=
  createDynamicGenerator r ctor nt asynchronous args.dropLast
    (args.getLast?.getD (.string JSString.empty)) opts

end Ecma262.Runtime
