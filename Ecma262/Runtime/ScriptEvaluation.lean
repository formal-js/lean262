module

public import Ecma262.Grammar.Contains
public import Ecma262.Runtime.LegacyFunctions

@[expose] public section

namespace Ecma262.Runtime
open Grammar

def directiveCandidates := Grammar.prologueCandidates
def scriptIsStrict := Grammar.hasUseStrictDirective

structure LexicalName where
  name : JSString
  constant : Bool

inductive VarScoped where
  | binding (names : List JSString)
  | function (name : JSString) (instantiate : EnvId → Option PrivateEnv → Program ObjectId)

def VarScoped.names : VarScoped → List JSString
  | .binding ns => ns
  | .function n _ => [n]

def globalRecord (env : EnvId) : Program GlobalEnv := do
  let .global g ← readEnv env | required none
  return g

/-- Include eligible block functions after all ordinary global declaration
checks, before creating global lexical bindings. -/
def globalDeclarationInstantiation (env : EnvId) (lexical : List LexicalName)
    (variables : List VarScoped) (sites : List Grammar.LegacyFunctions.Site := []) : Program Unit := do
  for binding in lexical do
    let g ← globalRecord env
    if hasLexicalDeclaration g binding.name then return ← .raise .syntaxError
    if ← hasRestrictedGlobalProperty g binding.name then return ← .raise .syntaxError
  for n in variables.flatMap VarScoped.names do
    if hasLexicalDeclaration (← globalRecord env) n then return ← .raise .syntaxError
  let mut funcs : List Nat := []
  let mut fnNames := []
  for (decl,i) in variables.zipIdx.reverse do
    if let .function n _ := decl then
      unless fnNames.contains n do
        unless ← canDeclareGlobalFunction (← globalRecord env) n do return ← .raise .typeError
        fnNames := n :: fnNames
        funcs := i :: funcs
  let mut vars := []
  for decl in variables do
    if let .binding names := decl then
      for n in names do
        unless fnNames.contains n do
          unless ← canDeclareGlobalVar (← globalRecord env) n do return ← .raise .typeError
          unless vars.contains n do vars := vars ++ [n]
  Runtime.LegacyFunctions.globalInstantiation env (fnNames ++ vars) sites
  for binding in lexical do
    createBinding env binding.name (if binding.constant then .immutableBinding true
                                   else .mutableBinding false)
  for i in funcs do
    if let some (.function n instantiate) := variables[i]? then
      let fn ← instantiate env none
      createGlobalFunctionBinding (← globalRecord env) n (.object fn) false
  for n in vars do createGlobalVarBinding (← globalRecord env) n false

/-- The code of a Script or function body as the runtime uses it: the
evaluation, the declarations that instantiation creates, and the Annex B
sites. It is the denotation of a lowered `ScriptBody`. -/
structure BodyCode where
  run : Statement
  lexical : List LexicalName := []
  variables : List VarScoped := []
  legacySites : List Grammar.LegacyFunctions.Site := []

def scriptContext (r : Realm) (id : Nat) : ExecutionContext :=
  {realm := r, templateRoot := 2*id, origin := some (.script id), variableEnv := some r.globalEnv,
   lexical := some r.globalEnv}

def scriptEvaluation (r : Realm) (id : Nat) (body : BodyCode) : Statement :=
  withContext (scriptContext r id) <| completed r do
    globalDeclarationInstantiation r.globalEnv body.lexical body.variables body.legacySites
    match ← body.run with
    | .normal none => return .normal (some .undefined)
    | c => return c

end Ecma262.Runtime
