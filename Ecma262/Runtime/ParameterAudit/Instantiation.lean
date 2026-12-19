module

public import Ecma262.Runtime.ParameterAudit.Binding
public import Ecma262.Runtime.ParameterAudit.Static
public import Ecma262.Runtime.FunctionExecution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ReferenceRecords ScriptSyntax

variable {δ : Dispatch} {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {nt : NT} {tree body : Node} {f : Frame} {ps : List Parameter}
    {fn : ObjectId} {slots : FunctionSlots} {code : FunctionCode}

/-- Compiled code is the denotation of the data lowering. -/
theorem compiled_data (compiled : compileFunction r slots opts = .ok code) :
    ∃ data, compileFunctionData r slots opts = .ok data ∧ code = data.denote r := by
  unfold compileFunction at compiled
  cases h : compileFunctionData r slots opts with
  | error e => rw [h] at compiled; cases compiled
  | ok data => rw [h] at compiled; cases compiled; exact ⟨data,rfl,rfl⟩

theorem compiled_parameters (compiled : compileFunction r slots opts = .ok code) :
    translateBody r (slots.config r) opts slots.params (0::slots.site.path) = .ok (.params code.params) := by
  obtain ⟨code,data,rfl⟩ := compiled_data compiled
  change translateBody r (slots.config r) opts slots.params (0::slots.site.path) = .ok (.params code.params)
  have compiled := data
  unfold compileFunctionData at compiled
  dsimp only at compiled
  cases params : translateBody r (slots.config r) opts slots.params (0::slots.site.path) with
  | error e => rw [params] at compiled; contradiction
  | ok piece =>
    rw [params] at compiled
    cases piece <;> try contradiction
    rename_i items
    simp only [Bind.bind,Except.bind] at compiled
    split at compiled
    · cases rhs : translateBody r (slots.config r) opts slots.code (1::slots.site.path) with
      | error e => rw [rhs] at compiled; contradiction
      | ok piece =>
        rw [rhs] at compiled
        cases piece <;> try contradiction
        cases compiled
        rfl
    · split at compiled <;> split at compiled <;> try contradiction
      all_goals
        cases body : translateBody r (slots.config r) opts slots.code (1::slots.site.path) with
        | error e => rw [body] at compiled; contradiction
        | ok piece =>
          rw [body] at compiled
          cases piece <;> try contradiction
          dsimp only at compiled
          split at compiled <;> try contradiction
          cases compiled
          rfl

/-- The declaration environment exists before any argument is read. A
duplicate anywhere in the parameter list causes every newly created
binding to be preinitialized to undefined. -/
def prepare (r : Realm) (fn : ObjectId) (slots : FunctionSlots) (code : FunctionCode)
    (args : List Value) (names : List JSString) (simple : Bool) : Program EnvId := do
  let expressions := containsExpression code.params
  let funcs := (functionsToInitialize code.body.variables).map Prod.fst
  let needsArgs := argumentsObjectNeeded slots.thisMode names expressions funcs
    (code.body.lexical.map LexicalName.name)
  let callee ← required (← currentContext).lexical
  let env ← if slots.strict || !expressions then pure callee else do
    let e ← newEnv (.declarative (.create (some callee)))
    setLexicalEnvironment (some e)
    pure e
  for name in names do
    unless ← hasBinding r (← readEnv env) name do
      createBinding env name (.mutableBinding false)
      if !decide names.Nodup then initializeBinding env name .undefined
  if needsArgs then
    let obj ← if slots.strict || !simple then createUnmappedArgumentsObject r args
      else createMappedArgumentsObject r fn names args env
    createBinding env (lit "arguments")
      (if slots.strict then .immutableBinding false else .mutableBinding false)
    initializeBinding env (lit "arguments") (.object obj)
  return env

/-- The continuation begins only after successful parameter binding.
With parameter expressions, a distinct variable environment receives
copies of the shared names not shadowed by a hoisted function. -/
def afterBinding (slots : FunctionSlots) (code : FunctionCode) (names : List JSString)
    (env : EnvId) : Program Unit := do
  let expressions := containsExpression code.params
  let selected := functionsToInitialize code.body.variables
  let fnNames := selected.map Prod.fst
  let needsArgs := argumentsObjectNeeded slots.thisMode names expressions fnNames
    (code.body.lexical.map LexicalName.name)
  let paramBindings := if needsArgs then names ++ [lit "arguments"] else names
  let vars ← if expressions then do
    let e ← newEnv (.declarative (.create (some env)))
    setVariableEnvironment e
    pure e
    else pure env
  let mut instantiated := if expressions then [] else paramBindings
  for n in code.body.variables.flatMap VarScoped.names do
    unless instantiated.contains n do
      instantiated := n :: instantiated
      createBinding vars n (.mutableBinding false)
      let initial ← if expressions && paramBindings.contains n && !fnNames.contains n
        then getBindingValue env n false else pure Value.undefined
      initializeBinding vars n initial
  LegacyFunctions.functionInstantiation vars names instantiated code.body.legacySites
  let lex ← if slots.strict then pure vars else newEnv (.declarative (.create (some vars)))
  setLexicalEnvironment (some lex)
  for decl in code.body.lexical do
    createBinding lex decl.name (if decl.constant then .immutableBinding true else .mutableBinding false)
  for (n,make) in selected do
    let closure ← make lex slots.privateEnv
    setMutableBinding vars n (.object closure) false

theorem phases (r : Realm) (fn : ObjectId) (slots : FunctionSlots) (code : FunctionCode)
    (args : List Value) :
    functionDeclarationInstantiation r fn slots code args =
      Program.bind (prepare r fn slots code args (parameterNames code.params) (simpleParameters code.params))
        (fun env => Program.bind (bindParameters r code.params args env
          (!decide (parameterNames code.params).Nodup) slots.strict)
          (fun _ => afterBinding slots code (parameterNames code.params) env)) := by
  simp only [functionDeclarationInstantiation,prepare,afterBinding,Bind.bind,Program.bind_assoc,Ecma262.Runtime.Program.if_bind,Ecma262.Runtime.Program.pure_bind]

theorem instantiation (args : List Value) (facts : Metadata nt f code.params)
    (treeEq : slots.params = f.node nt) (bound : boundNames slots.params = .ok names) :
    run δ (functionDeclarationInstantiation r fn slots code args) =
      followed (run δ (prepare r fn slots code args names (SourceCode.simpleParameters slots.params)))
        fun env => followed (arguments δ r args) fun it =>
          followed (initializeList δ r slots.strict
            (if names.Nodup then some env else none) code.params it)
            fun _ => run δ (afterBinding slots code names env) := by
  rw [treeEq,facts.bound] at bound
  cases bound
  rw [phases,treeEq,facts.simple,run_bind]
  simp only [run_bind,run_binding,ArgumentAudit.followed_assoc]
  by_cases dup : (parameterNames code.params).Nodup <;> simp [dup]

end Ecma262.Runtime.ParameterAudit
