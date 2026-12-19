module

public import Ecma262.Grammar.LegacyFunctions
public import Ecma262.Runtime.Syntax
public import Ecma262.Runtime.Statement

@[expose] public section

namespace Ecma262.Runtime.LegacyFunctions

open Grammar.LegacyFunctions (Site)

def forCode (tree : Grammar.Node) (enabled : Bool) (basePath : List Nat := [])
    (legacyCatch : Bool := true) : Syntax.Translation (List Site) := do
  unless enabled do return []
  match Grammar.LegacyFunctions.candidates tree basePath legacyCatch with
  | .ok sites => return sites
  | .error .syntaxError => throw .syntaxError
  | .error .stringLimit => throw .stringLimit
  | .error (.invalidTree nt) => throw (.unsupported nt)

/-- Record the declarations with alternative evaluation in this activation
only. An eval, recursive call or generator resumption has its own frame. -/
def activate (paths : List (List Nat)) : Program Unit := do
  let ctx :: _ ← Program.issue .contexts | required none
  Program.issue (.replaceTop {ctx with legacyFunctions := paths})

/-- The parameter exclusion suppresses both effects. The arguments
exception suppresses only binding creation. An ordinary var or function
already instantiated also suppresses only binding creation. -/
def functionInstantiation (vars : EnvId) (params instantiated : List JSString)
    (sites : List Site) : Program Unit := do
  if sites.isEmpty then return ()
  let mut names := instantiated
  let mut paths := []
  for site in sites do
    unless params.contains site.name do
      unless names.contains site.name || site.name == lit "arguments" do
        createBinding vars site.name (.mutableBinding false)
        initializeBinding vars site.name .undefined
        names := names ++ [site.name]
      paths := paths ++ [site.path]
  activate paths

/-- CanDeclareGlobalVar can trigger proxy traps. It is performed for each
unshadowed occurrence even when creation has already been suppressed. -/
def globalInstantiation (env : EnvId) (declared : List JSString) (sites : List Site) :
    Program Unit := do
  if sites.isEmpty then return ()
  let mut names := declared
  let mut paths := []
  for site in sites do
    let .global g ← readEnv env | return ← required none
    unless hasLexicalDeclaration g site.name do
      if ← canDeclareGlobalVar g site.name then
        unless names.contains site.name do
          createGlobalVarBinding g site.name false
          names := names ++ [site.name]
        paths := paths ++ [site.path]
  activate paths

/-- Inspect all intervening non-object environments, stopping *before*
the variable environment. The optional catch exception applies here to
the environment for a Catch clause, irrespective of parameter shape. -/
def evalShadowed (r : Realm) (vars lex : EnvId) (name : JSString)
    (legacyCatch : Bool) : Program Bool :=
  Program.repeatFrom (lex,false) fun (id,found) => do
    if id == vars then return .inr found
    let env ← readEnv id
    let mut shadowed := found
    unless (match env with | .object _ => true | _ => false) do
      if ← hasBinding r env name then
        let fromCatch := match env with
          | .declarative d => d.isCatch
          | _ => false
        unless legacyCatch && fromCatch do shadowed := true
    return .inl (← required env.outer,shadowed)

/-- The eval-specific insertion point uses deletable bindings. Suppress
an individual rewrite if a lexical shadow or the global object's state
prevents its var declaration. -/
def evalInstantiation (r : Realm) (vars lex : EnvId) (declared : List JSString)
    (sites : List Site) (legacyCatch : Bool := true) : Program Unit := do
  if sites.isEmpty then return ()
  let mut names := declared
  let mut paths := []
  for site in sites do
    unless ← evalShadowed r vars lex site.name legacyCatch do
      let env ← readEnv vars
      let definable ← match env with
        | .global g => if hasLexicalDeclaration g site.name then pure false
                       else canDeclareGlobalVar g site.name
        | _ => pure true
      if definable then
        unless names.contains site.name do
          match env with
          | .global g => createGlobalVarBinding g site.name true
          | _ =>
            unless ← hasBinding r env site.name do
              createBinding vars site.name (.mutableBinding true)
              initializeBinding vars site.name .undefined
          names := names ++ [site.name]
        paths := paths ++ [site.path]
  activate paths

/-- At the original declaration site use the current block binding. Do
not instantiate a second function or search through a with environment. -/
def evaluate (path : List Nat) (name : JSString) : Statement := do
  let ctx ← currentContext
  if ctx.legacyFunctions.contains path then
    let vars ← required ctx.variableEnv
    let block ← required ctx.lexical
    let obj ← getBindingValue block name false
    setMutableBinding vars name obj false
  return .normal none

end Ecma262.Runtime.LegacyFunctions
