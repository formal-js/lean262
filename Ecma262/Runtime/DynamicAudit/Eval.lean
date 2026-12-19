module

public import Ecma262.Runtime.DynamicAudit.Parse

@[expose] public section

namespace Ecma262.Runtime.DynamicAudit
open Grammar Grammar.SourceCode

def evalEntry (direct strict : Bool) (loc : EvalLocation) : Entry :=
  .eval (if direct then some ⟨strict,loc.inFunction,loc.inMethod,loc.derived,loc.field⟩ else none)

theorem eval_mode (direct strict : Bool) (loc : EvalLocation) (features : Features) (tree : Node) :
    let entry := evalEntry direct strict loc
    entry.config features = {annexB := features.annexB,strict := direct && strict} ∧
    entry.origin.initial tree = ((direct && strict) || scriptIsStrict tree) := by
  cases direct <;> exact ⟨rfl,rfl⟩

theorem indirect_builtin (r : Realm) (fn : ObjectId) (receiver v : Value) (args : List Value) :
    builtinCall r fn .eval receiver (v :: args) = performEval r v false false := rfl

theorem direct_dispatch (initial r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sortPolicy : Option Sort.Policy) (v : Value) (strict : Bool) :
    (ecmaDispatch initial opts host sortPolicy).eval r v strict =
      some (performEval r v strict true opts) := rfl

def evalRequest (r : Realm) (v : Value) (text : JSString) (direct : Bool) : Compilation :=
  ⟨r,[],text,text,if direct then .direct else .indirect,[],v⟩

variable {δ : Dispatch} {h mid checked here h' : Heap} {r : Realm} {opts : ScriptSyntax.Options}
    {v : Value} {text : JSString} {strict direct : Bool} {loc : EvalLocation}
    {tree : Node} {err : Abrupt} {result : Outcome Value}

theorem eval_no_code (noCode : Runs δ h (codeForEval v) mid (.ok none)) :
    Runs δ h (performEval r v strict direct opts) mid (.ok v) := by
  unfold performEval
  exact Runs.bind_normal noCode .done

theorem eval_denied (obtained : Runs δ h (codeForEval v) mid (.ok (some text)))
    (denied : Runs δ mid (δ.host.ensureCompile (evalRequest r v text direct)) h' (.error err))
    (valid : Host.normalOrThrow (α := Unit) (.error err) = true) :
    Runs δ h (performEval r v strict direct opts) h' (.error err) := by
  unfold performEval
  apply Runs.bind_normal obtained
  exact .step (.ensureCompile denied valid) .done

/-- An indirect eval does not inspect the caller's this environment. -/
theorem indirect_location : Runs δ h (evalLocation false) h (.ok {}) := .done

/-- Continuation at the ParseText boundary. In particular the empty
Script returns without allocating a context or instantiating declarations. -/
def afterScript (r : Realm) (opts : ScriptSyntax.Options) (strict direct : Bool)
    (loc : EvalLocation) (tree : Node) : Program Value := do
  if tree.children.isEmpty then return .undefined
  checkSource r opts (evalEntry direct strict loc) tree
  let mode := strict || scriptIsStrict tree
  let cfg : Config := {annexB := r.browser,strict := mode}
  unless validLabelsFor cfg tree do return ← .raise .syntaxError
  match ScriptSyntax.translateBody r cfg opts tree with
  | .error err => syntaxFailure err
  | .ok (.body body) =>
    if body.freeBreak || body.freeContinue || body.usingDecl || !body.namesValid then
      return ← .raise .syntaxError
    match ScriptSyntax.withLegacySites cfg opts tree [] body with
    | .error err => syntaxFailure err
    | .ok code => evalScript r tree (code.denote r) mode direct opts.legacyCatchVar
  | .ok _ => Program.issue (.outsideFragment (some .Script))

theorem eval_steps (obtained : Runs δ h (codeForEval v) mid (.ok (some text)))
    (allowed : Runs δ mid (δ.host.ensureCompile (evalRequest r v text direct)) checked (.ok ()))
    (located : Runs δ checked (evalLocation direct) here (.ok loc))
    (parsed : Runs δ here (parseGoal {annexB := r.browser,strict} .Script [] text) here (.ok tree))
    (rest : Runs δ here (afterScript r opts strict direct loc tree) h' result) :
    Runs δ h (performEval r v strict direct opts) h' result := by
  unfold performEval
  apply Runs.bind_normal obtained
  refine .step (.ensureCompile allowed rfl) ?_
  apply Runs.bind_normal located
  exact Runs.bind_normal parsed rest

theorem eval_empty (empty : tree.children.isEmpty = true) :
    afterScript r opts strict direct loc tree = .done .undefined := by
  simp only [afterScript,empty,ite_true]
  rfl

theorem eval_source_error (nonempty : tree.children.isEmpty = false)
    (invalid : check (evalEntry direct strict loc) (sourceFeatures r opts) tree = .error .syntaxError) :
    afterScript r opts strict direct loc tree = .raise .syntaxError := by
  simp only [afterScript,nonempty,Bool.false_eq_true,ite_false,checkSource,invalid]
  rfl

structure EvalTranslation (r : Realm) (opts : ScriptSyntax.Options) (mode : Bool)
    (tree : Node) (body code : ScriptBody) : Prop where
  nonempty : tree.children.isEmpty = false
  labelled : validLabelsFor {annexB := r.browser,strict := mode} tree = true
  translated : ScriptSyntax.translateBody r {annexB := r.browser,strict := mode} opts tree =
    .ok (.body body)
  checked : (body.freeBreak || body.freeContinue || body.usingDecl || !body.namesValid) = false
  legacy : ScriptSyntax.withLegacySites {annexB := r.browser,strict := mode} opts tree [] body = .ok code

/-- Both direct and indirect calls, including host-provided code for
objects. The inherited strict flag can be set only for a direct call.
All heap changes and either kind of completion are retained. -/
theorem eval_accepted {body code : ScriptBody}
    (obtained : Runs δ h (codeForEval v) mid (.ok (some text)))
    (allowed : Runs δ mid (δ.host.ensureCompile (evalRequest r v text direct)) checked (.ok ()))
    (located : Runs δ checked (evalLocation direct) here (.ok loc))
    (parsed : Accepted (evalEntry direct strict loc) (sourceFeatures r opts)
      (UTF16.stringToCodePoints text) tree)
    (translated : EvalTranslation r opts ((direct && strict) || scriptIsStrict tree) tree body code)
    (run : Runs δ here (evalScript r tree (code.denote r) ((direct && strict) || scriptIsStrict tree)
      direct opts.legacyCatchVar) h' result) :
    Runs δ h (performEval r v (direct && strict) direct opts) h' result := by
  apply eval_steps (tree := tree) obtained allowed located
  · have parse := parse_success (δ := δ) (h := here) parsed.parsed parsed.patterns rfl
    cases direct <;> exact parse
  · have same : evalEntry direct (direct && strict) loc = evalEntry direct strict loc := by
      cases direct <;> rfl
    simp only [afterScript,translated.nonempty,Bool.false_eq_true,ite_false,checkSource,same,
      parsed.errors,translated.labelled,ite_true,translated.translated,translated.checked,translated.legacy]
    exact run


def frameBody (r : Realm) (tree : Node) (code : BodyCode) (frame : ExecutionContext)
    (vars lex : EnvId) (mode legacyCatch : Bool) : Program Value :=
  exposeThrow r do
    evalDeclarationInstantiation r tree code vars lex frame.privateEnv mode legacyCatch
    match ← code.run with
    | .normal result => return result.getD .undefined
    | .throw value => .fail (.thrown value)
    | _ => required none

/-- PerformEval creates a fresh lexical environment in every case. Only
non-strict direct eval reuses the caller's variable environment, and only
direct eval has access to the caller's private environment. The original
context stack is restored on both normal and abrupt completion. -/
theorem eval_frame {caller : ExecutionContext} {stack : ContextStack}
    (top : h.contexts = caller :: stack) (id : EnvId) (fresh : h.envs id = none)
    (callerVars : EnvId) (bound : direct = true → strict = false → caller.variableEnv = some callerVars)
    (code : BodyCode) (legacyCatch : Bool) :
    let outer := if direct then caller.lexical else some r.globalEnv
    let env := Environment.declarative (.create outer)
    let allocated := {h with envs := fun i => if i = id then some env else h.envs i, envsBounded := h.envsBounded.update id env}
    let templates := tree.contains .TemplateLiteral
    let start := if templates then {allocated with dynamicRootCount := h.dynamicRootCount + 1}
                 else allocated
    let root := if templates then 2*h.dynamicRootCount+1 else 0
    let vars := if strict then id else if direct then callerVars else r.globalEnv
    let frame : ExecutionContext :=
      {realm := r,origin := caller.origin,lexical := some id,variableEnv := some vars,
       privateEnv := if direct then caller.privateEnv else none,templateRoot := root}
    Runs δ {start with contexts := frame :: h.contexts}
        (frameBody r tree code frame vars id strict legacyCatch) h' result →
      Runs δ h (evalScript r tree code strict direct legacyCatch)
        {h' with contexts := h.contexts} result := by
  intro outer env allocated templates start root vars frame run
  have context : Runs δ h currentContext h (.ok caller) := by
    refine .step .contexts ?_
    rw [top]
    exact .step .resolve .done
  unfold evalScript
  apply Runs.bind_normal context
  refine .step (.newEnv fresh) ?_
  dsimp only [start,frame,root,templates,vars] at run
  cases flag : tree.contains .TemplateLiteral <;> simp only [flag,ite_true,Bool.false_eq_true,ite_false] at run
  · have next := withContext_restores _ allocated _ _ _ _ run
    cases strict <;> cases direct
    all_goals first | exact next | rw [bound rfl rfl]; exact .step .resolve next
  · have next := withContext_restores _
      {allocated with dynamicRootCount := h.dynamicRootCount + 1} _ _ _ _ run
    cases strict <;> cases direct
    all_goals first
      | exact .step .newTemplateRoot next
      | rw [bound rfl rfl]; exact .step .resolve (.step .newTemplateRoot next)

end Ecma262.Runtime.DynamicAudit
