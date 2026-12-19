module

public import Ecma262.Runtime.Statement

@[expose] public section

namespace Ecma262.Runtime

def testCondition (r : Realm) (test : Evaluation) : Program Bool := do
  return (← evalValue r test).toBoolean r.options.web

def whileLoop (r : Realm) (test : Evaluation) (body : Statement)
    (labels : List JSString) : Statement :=
  Program.repeatFrom Value.undefined fun value => do
    unless ← testCondition r test do return .inr (.normal (some value))
    let result ← body
    unless result.loopContinues labels do return .inr (result.updateEmpty value)
    return .inl (result.value.getD value)

def doWhileLoop (r : Realm) (body : Statement) (test : Evaluation)
    (labels : List JSString) : Statement :=
  Program.repeatFrom Value.undefined fun value => do
    let result ← body
    unless result.loopContinues labels do return .inr (result.updateEmpty value)
    let v := result.value.getD value
    unless ← testCondition r test do return .inr (.normal (some v))
    return .inl v

def createPerIterationEnvironment (names : List JSString) : Program Unit := do
  unless names.isEmpty do
    let previous ← required (← currentContext).lexical
    let outer ← required (← readEnv previous).outer
    let env ← newEnv (.declarative (.create (some outer)))
    for name in names do
      createBinding env name (.mutableBinding false)
      initializeBinding env name (← getBindingValue previous name true)
    setLexicalEnvironment (some env)

def forBody (r : Realm) (test increment : Option Evaluation) (body : Statement)
    (names labels : List JSString) : Statement := do
  createPerIterationEnvironment names
  Program.repeatFrom Value.undefined fun value => do
    if let some check := test then
      unless ← testCondition r check do return .inr (.normal (some value))
    let result ← body
    unless result.loopContinues labels do return .inr (result.updateEmpty value)
    let next := result.value.getD value
    createPerIterationEnvironment names
    if let some inc := increment then
      let _ ← evalValue r inc
    return .inl next

inductive ForInit where
  | expression (expr : Option Evaluation)
  | variables (decls : Statement)
  | lexical (constant : Bool) (names : List JSString) (decls : Statement)

def forDeclarationInstantiation (env : EnvId) (names : List JSString) (constant : Bool) :
    Program Unit := do
  for n in names do
    createBinding env n (if constant then .immutableBinding true else .mutableBinding false)

def forLoop (r : Realm) (init : ForInit) (test increment : Option Evaluation) (body : Statement)
    (labels : List JSString) (waitFor : Option AwaitOp := none) : Statement := do
  match init with
  | .expression expr =>
    if let some e := expr then
      let _ ← evalValue r e
    forBody r test increment body [] labels
  | .variables decls =>
    let result ← decls
    let .normal _ := result | return result
    forBody r test increment body [] labels
  | .lexical constant names decls =>
    let env ← newEnv (.declarative (.create (← currentContext).lexical))
    forDeclarationInstantiation env names constant
    let loopBody : Statement := do
      let result ← decls
      let .normal _ := result | return result
      forBody r test increment body (if constant then [] else names) labels
    scopeWithDisposal r env loopBody waitFor

structure CaseClause where
  selector : Evaluation
  body : Statement

structure CaseBlock where
  beforeDefault : List CaseClause
  defaultPart : Option (Statement × List CaseClause)

def caseSelected (r : Realm) (input : Value) (clause : CaseClause) : Program Bool := do
  return input.isStrictlyEqual (← evalValue r clause.selector)

def selectedIndex (r : Realm) (input : Value) : List CaseClause → Program (Option Nat)
  | [] => return none
  | c :: rest => do
    if ← caseSelected r input c then return some 0
    return (← selectedIndex r input rest).map Nat.succ

/-- Once a case matches, the selectors of all later clauses are skipped.
If the match precedes default, execution falls through the default as well. -/
def caseBlockEvaluation (r : Realm) (input : Value) (block : CaseBlock) : Statement := do
  let initial ← selectedIndex r input block.beforeDefault
  let execute := fun (bodies : List Statement) =>
    sequence (.done (.normal (some .undefined)) :: bodies)
  let leading := (block.beforeDefault.drop (initial.getD block.beforeDefault.length)).map CaseClause.body
  let some (defaultBody,after) := block.defaultPart | execute leading
  let trailing := after.map CaseClause.body
  if initial.isSome then return ← execute (leading ++ defaultBody :: trailing)
  match ← selectedIndex r input after with
  | some i => execute (trailing.drop i)
  | none => execute (defaultBody :: trailing)

def switchStatement (r : Realm) (expr : Evaluation) (decls : List BlockDeclaration)
    (cases : CaseBlock) (legacyFunctions : Bool) : Statement := do
  let value ← evalValue r expr
  let env ← newEnv (.declarative (.create (← currentContext).lexical))
  blockDeclarationInstantiation env decls (r.browser || legacyFunctions)
  withLexicalEnvironment env (caseBlockEvaluation r value cases)

theorem switch_skips_later_test (r : Realm) (unreached : Evaluation) :
    caseBlockEvaluation r .null
      ⟨[⟨.done (.value .null),emptyStatement⟩],
       some (.done (.normal (some (.boolean true))),[⟨unreached,breakStatement none⟩])⟩ =
      .done (.breakLoop (some (.boolean true)) none) := rfl

theorem break_label_kept (v : Option Value) (target : JSString) :
    unlabelledBreak (.breakLoop v (some target)) = .breakLoop v (some target) := rfl

theorem while_false (r : Realm) (body : Statement) (labels : List JSString)
    (δ : Dispatch) (h : Heap) :
    Runs δ h (whileLoop r (.done (.value (.boolean false))) body labels)
      h (.ok (.normal (some .undefined))) := by
  refine .loop ?_ .done
  exact .stop .done

end Ecma262.Runtime
