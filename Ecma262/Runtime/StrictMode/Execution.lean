module

public import Ecma262.Runtime.Conformance
public import Ecma262.Runtime.FunctionAudit

@[expose] public section

namespace Ecma262.Runtime.AnnexC
open Grammar

variable {δ : Dispatch} {h h' : Heap} {r : Realm}

/-- An unresolvable strict write has no global-object side effect. -/
theorem unresolvable (name : JSString) (value : Value) :
    Runs δ h (putValue r (.ref ⟨.unresolved name,true⟩) value) h
      (.error (.fault .referenceError)) := .done

/-- This covers a non-writable property, a missing setter, a failed
extension and every exotic [[Set]] returning false. Preserve any side
effects of the internal operation before raising the exception. -/
theorem set_failed {o : ObjectId} {k : Key} {value : Value} {recv : Option Value}
    (failed : Executes δ h (.invoke o (.set k value (recv.getD (.object o)))) h' (.ok false)) :
    Runs δ h (putValue r (.ref ⟨.property (.object o) (.inl (keyValue k)) recv,true⟩) value)
      h' (.error (.fault .typeError)) := by
  cases k <;> exact .step failed .done

theorem delete_failed {o : ObjectId} {k : Key}
    (failed : Executes δ h (.invoke o (.delete k)) h' (.ok false)) :
    Runs δ h (deleteOperand r (.ref ⟨.property (.object o) (.inl (keyValue k)) none,true⟩))
      h' (.error (.fault .typeError)) := by
  cases k <;> exact .step failed .done

/-- Includes primitives, null and undefined. No conversion command can
intervene between the incoming value and the new this binding. -/
theorem bind_this (ctx : ExecutionContext) (id : EnvId) (fn : ObjectId)
    (outer : EnvId) (target : Option ObjectId) (recv : Value)
    (lex : ctx.lexical = some id)
    (found : h.envs id = some (.function (.create fn false outer target))) :
    let env := Environment.function
      {FunctionEnv.create fn false outer target with thisBinding := .initialized recv}
    Runs δ h (ordinaryCallBindThis ctx .strict recv)
      {h with envs := fun i => if i = id then some env else h.envs i, envsBounded := h.envsBounded.update id env} (.ok ()) := by
  intro env
  unfold ordinaryCallBindThis
  rw [lex]
  exact .step .resolve (.step (.readEnv found) (.step (.writeEnv found) .done))

theorem call_forwards {target : ObjectId} {cell : Cell}
    {recv : Value} {args : List Value} {result : Outcome Value}
    (found : h.objects target = some cell) (callable : cell.callable = true)
    (called : Executes δ {h with contexts := releaseTop h.contexts}
      (.invoke target (.call recv args)) h' result) :
    Runs δ h (functionCall (.object target) recv args) h' result := by
  refine .step (.read found) ?_
  simp only [Program.bind,pure,Program.done,callable,ite_true]
  refine .step .contexts (.step .replaceContexts (.step (.read found) ?_))
  simp only [Program.bind,callable,ite_true]
  exact .step called .done

theorem apply_forwards {target : ObjectId} {cell current : Cell} {mid : Heap}
    {recv array : Value} {args : List Value} {result : Outcome Value}
    (found : h.objects target = some cell) (callable : cell.callable = true)
    (arguments : Runs δ h (if array = .undefined ∨ array = .null then pure []
      else createListFromArrayLike r array Program.done) mid (.ok args))
    (now : mid.objects target = some current) (still : current.callable = true)
    (called : Executes δ {mid with contexts := releaseTop mid.contexts}
      (.invoke target (.call recv args)) h' result) :
    Runs δ h (functionApply r (.object target) recv array) h' result := by
  refine .step (.read found) ?_
  simp only [Program.bind,pure,Program.done,callable,ite_true]
  split at arguments <;> rename_i cond <;> simp only [cond,ite_true,ite_false] <;> apply Runs.bind_normal arguments
  all_goals
  refine .step .contexts (.step .replaceContexts (.step (.read now) ?_))
  simp only [Program.bind,still,ite_true]
  exact .step called .done

/-- Strict eval uses its own new declarative environment for both
declaration kinds. Direct eval keeps lexical access to the caller.
Indirect eval starts at the global environment instead. -/
def strictEvalFrame (r : Realm) (caller : ExecutionContext) (direct : Bool)
    (fresh : EnvId) (root : Nat) : ExecutionContext :=
  {realm := r,origin := caller.origin,lexical := some fresh,variableEnv := some fresh,
   privateEnv := if direct then caller.privateEnv else none,templateRoot := root}

def evalInFrame (r : Realm) (tree : Node) (body : BodyCode)
    (frame : ExecutionContext) (env : EnvId) (legacyCatch : Bool) : Program Value :=
  exposeThrow r do
    evalDeclarationInstantiation r tree body env env frame.privateEnv true legacyCatch
    match ← body.run with
    | .normal result => return result.getD .undefined
    | .throw v => .fail (.thrown v)
    | _ => required none

theorem strict_eval {caller : ExecutionContext} {stack : ContextStack}
    (here : h.contexts = caller :: stack) (id : EnvId) (fresh : h.envs id = none)
    (tree : Node) (body : BodyCode) (direct legacyCatch : Bool) (result : Outcome Value) :
    let outer := if direct then caller.lexical else some r.globalEnv
    let env := Environment.declarative (.create outer)
    let allocated := {h with envs := fun i => if i = id then some env else h.envs i, envsBounded := h.envsBounded.update id env}
    let templates := tree.contains .TemplateLiteral
    let start := if templates then {allocated with dynamicRootCount := h.dynamicRootCount + 1}
                 else allocated
    let root := if templates then 2*h.dynamicRootCount+1 else 0
    let frame := strictEvalFrame r caller direct id root
    Runs δ {start with contexts := frame :: h.contexts}
        (evalInFrame r tree body frame id legacyCatch) h' result →
      Runs δ h (evalScript r tree body true direct legacyCatch)
        {h' with contexts := h.contexts} result := by
  intro outer env allocated templates start root frame run
  have context : Runs δ h currentContext h (.ok caller) := by
    refine .step .contexts ?_
    rw [here]
    exact .step .resolve .done
  unfold evalScript
  apply Runs.bind_normal context
  refine .step (.newEnv fresh) ?_
  dsimp only [start,frame,root,templates] at run
  cases flag : tree.contains .TemplateLiteral <;> simp only [flag,ite_true,Bool.false_eq_true,ite_false] at run
  · exact withContext_restores _ allocated _ _ _ _ run
  · exact .step .newTemplateRoot (withContext_restores _
      {allocated with dynamicRootCount := h.dynamicRootCount + 1} _ _ _ _ run)

/-- For arbitrary formals and declarations, when an arguments object is
needed the unmapped constructor is followed by an immutable local
binding. The continuation includes parameter initializers and the body
declarations, and is independent of the fresh object identity. -/
theorem strict_arguments (fn : ObjectId) (slots : FunctionSlots) (code : FunctionCode)
    (args : List Value) (strict : slots.strict = true)
    (unique : (parameterNames code.params).Nodup)
    (needed : argumentsObjectNeeded slots.thisMode (parameterNames code.params)
      (containsExpression code.params) ((functionsToInitialize code.body.variables).map Prod.fst)
      (code.body.lexical.map LexicalName.name) = true) :
    ∃ rest : EnvId → Program Unit,
      functionDeclarationInstantiation r fn slots code args = (do
        let env ← required (← currentContext).lexical
        for n in parameterNames code.params do
          unless ← hasBinding r (← readEnv env) n do
            createBinding env n (.mutableBinding false)
        let obj ← createUnmappedArgumentsObject r args
        createBinding env (lit "arguments") (.immutableBinding false)
        initializeBinding env (lit "arguments") (.object obj)
        rest env) := by
  unfold functionDeclarationInstantiation
  simp only [strict,needed,Bool.true_or,ite_true,unique,decide_true,Bool.not_true,
    Bool.false_eq_true,ite_false]
  exact ⟨_,rfl⟩

def unmappedCell (r : Realm) : Cell :=
  {base := Ordinary.create (some r.objectProto),parameterMap := true}

def calleeDescriptor (r : Realm) : Descriptor :=
  let poison := some (some r.throwTypeError)
  ⟨.accessor poison poison,some false,some false⟩

/-- Allocation uses the ordinary internal methods, with no parameter
map object. Both callee accessors are the realm's thrower and the
definition is non-enumerable and non-configurable. -/
theorem unmapped_arguments (args : List Value) (obj : ObjectId) (fresh : h.objects obj = none)
    {a b c : Heap}
    (length : Runs δ (h.set obj (unmappedCell r)) (argumentsLength obj args) a (.ok ()))
    (indices : Runs δ a (indexedArguments obj args) b (.ok ()))
    (iterator : Runs δ b (createNonEnumerableDataPropertyOrThrow obj (.sym r.iteratorSymbol)
      (.object r.arrayValues)) c (.ok ()))
    (callee : Executes δ c (.invoke obj (.defineOwn (key "callee") (calleeDescriptor r))) h'
      (.ok true)) :
    Runs δ h (createUnmappedArgumentsObject r args) h' (.ok obj) := by
  refine .step (.alloc fresh) ?_
  apply Runs.bind_normal length
  apply Runs.bind_normal indices
  apply Runs.bind_normal iterator
  exact .step callee .done

theorem poison (r : Realm) (recv : Value) (args : List Value) :
    Runs δ h (builtinCall r r.throwTypeError .throwTypeError recv args) h
      (.error (.fault .typeError)) := .done

theorem no_function_extensions {origin : Conformance.Origin} {cell : Cell} {slots : FunctionSlots}
    (legal : Conformance.creationAllowed origin cell) (actual : cell.flavor = .function slots)
    (strict : slots.strict = true) :
    cell.base.own (key "caller") = none ∧ cell.base.own (key "arguments") = none := by
  apply legal.1
  simp [Conformance.protectedFunction,actual,strict]

end Ecma262.Runtime.AnnexC
