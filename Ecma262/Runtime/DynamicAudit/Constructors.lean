module

public import Ecma262.Runtime.DynamicAudit.Preparation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicAudit
open Grammar Grammar.SourceCode

def generator : DynamicKind → Bool
  | .generator | .asyncGenerator => true
  | _ => false

def asyncMode : DynamicKind → Bool
  | .asynchronous | .asyncGenerator => true
  | _ => false

/-- All four function kinds close over the current global environment.
The fallback prototype comes from the constructor's realm. Only the
normal function is itself constructible. -/
def instantiate (kind : DynamicKind) (r : Realm) (target : ObjectId) (source : JSString)
    (params body : Node) : Program ObjectId := do
  let proto ← getPrototypeFromConstructor r target (fallback kind)
  let fn ← ordinaryFunctionCreate proto (UTF16.stringToCodePoints source) params body
    (hasUseStrictDirective body) false r.globalEnv none (asyncMode kind)
  if generator kind then
    nameGeneratorClosure r fn (.inl (key "anonymous")) (asyncMode kind)
  else
    setFunctionName fn (.inl (key "anonymous"))
    unless asyncMode kind do makeConstructor r fn
  return fn

/-- What is left after the syntax checks for the third parse. Keep the
two stored fragments distinct from the expression in which they appear. -/
def finish (kind : DynamicKind) (r : Realm) (target : ObjectId) (source : JSString)
    (params body expr : Node) (opts : ScriptSyntax.Options) : Program ObjectId := do
  let cfg : Config := {annexB := r.browser}
  if generator kind then
    unless allPrivateIdentifiersValid expr [] do return ← .raise .syntaxError
    checkTranslation (ScriptSyntax.translateBody r cfg opts expr)
    instantiateDynamicGenerator r target (asyncMode kind) source params body
  else
    checkTranslation (ScriptSyntax.translateBody r cfg opts expr)
    unless allPrivateIdentifiersValid expr [] do return ← .raise .syntaxError
    instantiate kind r target source params body

def afterBody (kind : DynamicKind) (r : Realm) (target : ObjectId)
    (source : JSString) (params body : Node) (opts : ScriptSyntax.Options := {}) : Program ObjectId := do
  let cfg : Config := {annexB := r.browser}
  let strict := hasUseStrictDirective body
  checkSourceResult (checkTree {cfg with strict} (sourceFeatures r opts) body)
  if generator kind then
    unless validLabelsFor {cfg with strict} body do return ← .raise .syntaxError
  checkTranslation (ScriptSyntax.translateBody r {cfg with strict} opts body)
  let expr ← parseGoal cfg kind.expressionGoal [] source
  checkSourceResult (checkTree cfg (sourceFeatures r opts) expr)
  finish kind r target source params body expr opts

def afterHook (kind : DynamicKind) (r : Realm) (target : ObjectId)
    (joined wrapped source : JSString) (opts : ScriptSyntax.Options := {}) : Program ObjectId := do
  let cfg : Config := {annexB := r.browser}
  let params ← parseGoal cfg .FormalParameters kind.parameterFlags joined
  checkSourceResult (checkParameterFragment (sourceFeatures r opts) params)
  checkTranslation (ScriptSyntax.translateBody r cfg opts params)
  let body ← parseGoal cfg kind.bodyGoal kind.bodyFlags wrapped
  afterBody kind r target source params body opts

/-- Definitional agreement between both implementations of
CreateDynamicFunction and the split at the host hook. The request
contains the original arguments as well as the converted text. -/
theorem constructor_steps (kind : DynamicKind) (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (xs : List Value) (v : Value) (opts : ScriptSyntax.Options := {}) :
    create kind r ctor nt xs v opts = (do
      let texts ← xs.mapM (dynamicString r)
      let body ← dynamicString r v
      let joined ← buildString (List.intercalate [44] (texts.map Subtype.val))
      let wrapped ← buildString ([10] ++ body.val ++ [10])
      let source ← buildString (kind.assemble joined wrapped)
      Program.issue (.ensureCompile ⟨r,texts,body,source,.function,xs,v⟩)
      afterHook kind r (nt.getD ctor) joined wrapped source opts) := by
  cases kind <;> rfl

variable {opts : ScriptSyntax.Options} {r : Realm} {δ : Dispatch} {h mid endArgs checked h' : Heap} {kind : DynamicKind}
    {ctor : ObjectId} {nt : Option ObjectId} {xs : List Value} {v : Value}
    {texts : List JSString} {body : JSString} {src : DynamicSource kind texts body}
    {err : Abrupt} {out : Outcome ObjectId}

theorem body_failure (params : Converted δ r h xs mid texts)
    (abrupt : Runs δ mid (dynamicString r v) h' (.error err)) :
    Runs δ h (create kind r ctor nt xs v opts) h' (.error err) := by
  rw [constructor_steps (opts := opts)]
  apply Runs.bind_normal params.run
  exact Runs.bind_abrupt abrupt

theorem denied (params : Converted δ r h xs mid texts)
    (converted : Runs δ mid (dynamicString r v) endArgs (.ok body))
    (denied : Runs δ endArgs (δ.host.ensureCompile (request r xs v src)) h' (.error err))
    (valid : Host.normalOrThrow (α := Unit) (.error err) = true) :
    Runs δ h (create kind r ctor nt xs v opts) h' (.error err) := by
  rw [constructor_steps (opts := opts)]
  apply Runs.bind_normal params.run
  apply Runs.bind_normal converted
  apply Runs.bind_normal (build src.joined _ src.joined_eq)
  apply Runs.bind_normal (build src.bodyParse _ src.body_eq)
  apply Runs.bind_normal (build src.full _ src.full_eq)
  exact .step (.ensureCompile denied valid) .done

theorem approved (params : Converted δ r h xs mid texts)
    (converted : Runs δ mid (dynamicString r v) endArgs (.ok body))
    (allowed : Runs δ endArgs (δ.host.ensureCompile (request r xs v src)) checked (.ok ()))
    (rest : Runs δ checked (afterHook kind r (nt.getD ctor) src.joined src.bodyParse src.full opts) h' out) :
    Runs δ h (create kind r ctor nt xs v opts) h' out := by
  rw [constructor_steps (opts := opts)]
  apply Runs.bind_normal params.run
  apply Runs.bind_normal converted
  apply Runs.bind_normal (build src.joined _ src.joined_eq)
  apply Runs.bind_normal (build src.bodyParse _ src.body_eq)
  apply Runs.bind_normal (build src.full _ src.full_eq)
  exact .step (.ensureCompile allowed rfl) rest


theorem parameter_failure {p : Node} {joined wrapped source : JSString}
    (parsed : Runs δ h (parseGoal {annexB := r.browser} .FormalParameters kind.parameterFlags joined)
      h' (.ok p))
    (invalid : checkParameterFragment (sourceFeatures r opts) p = .error .syntaxError) :
    Runs δ h (afterHook kind r ctor joined wrapped source opts) h' (.error (.fault .syntaxError)) := by
  unfold afterHook
  apply Runs.bind_normal parsed
  rw [invalid]
  exact .done

/-- Detection at the body goal must not request an expression parse. -/
theorem body_error {p b : Node} {source : JSString}
    (invalid : checkTree (dynamicConfig (sourceFeatures r opts) b) (sourceFeatures r opts) b =
      .error .syntaxError) :
    afterBody kind r ctor source p b opts = .raise .syntaxError := by
  unfold afterBody
  unfold dynamicConfig sourceFeatures at invalid
  simp only [sourceFeatures,invalid]
  rfl

/-- These are the additional, executable translator premises. In
particular a successful derivation alone does not prove compilability.
The generator checks are applied only to the two generator kinds. -/
structure Translated (r : Realm) (kind : DynamicKind) (p b e : Node) (opts : ScriptSyntax.Options := {}) : Prop where
  parameters : checkTranslation (ScriptSyntax.translateBody r {annexB := r.browser} opts p) = .done ()
  code : checkTranslation (ScriptSyntax.translateBody r
    {annexB := r.browser,strict := hasUseStrictDirective b} opts b) = .done ()
  expression : checkTranslation (ScriptSyntax.translateBody r {annexB := r.browser} opts e) = .done ()
  labels : generator kind = true →
    validLabelsFor {annexB := r.browser,strict := hasUseStrictDirective b} b = true

private theorem finish_ok {p b e : Node} {source : JSString} (valid : Translated r kind p b e opts)
    (privateNames : allPrivateIdentifiersValid e [] = true) :
    finish kind r ctor source p b e opts = instantiate kind r ctor source p b := by
  cases kind <;> simp only [finish,generator,ite_true,Bool.false_eq_true,ite_false,
    valid.expression,privateNames]
  all_goals rfl

theorem accepted {p b e : Node}
    (parsed : DynamicAccepted (sourceFeatures r opts) src p b e)
    (translated : Translated r kind p b e opts)
    (closure : Runs δ h (instantiate kind r ctor src.full p b) h' out) :
    Runs δ h (afterHook kind r ctor src.joined src.bodyParse src.full opts) h' out := by
  unfold afterHook
  apply Runs.bind_normal (parse_success parsed.parameterParse parsed.parametersPatterns rfl)
  rw [parsed.standaloneParametersValid,translated.parameters]
  apply Runs.bind_normal (parse_success parsed.bodyParse parsed.bodyPatterns rfl)
  unfold afterBody
  have guards := parsed.bodyValid
  have combined := parsed.expressionValid
  unfold dynamicConfig sourceFeatures at guards
  unfold dynamicParseConfig sourceFeatures at combined
  have labelOk := translated.labels
  simp only [sourceFeatures,guards,translated.code]
  split
  all_goals
    first | simp only [labelOk (by assumption),ite_true] | skip
    apply Runs.bind_normal (parse_success parsed.expressionParse parsed.expressionPatterns rfl)
    rw [combined,finish_ok translated parsed.privateNames]
    exact closure

end Ecma262.Runtime.DynamicAudit
