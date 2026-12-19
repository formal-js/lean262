module

public import Ecma262.Runtime.Laws

@[expose] public section

namespace Ecma262.Runtime

def withContext (ctx : ExecutionContext) (body : Program α) : Program α := do
  let caller ← Program.issue .contexts
  Program.issue (.replaceContexts (ctx :: caller))
  let result ← body.capture
  Program.issue (.replaceContexts caller)
  Program.endWith result

/-- PrepareForTailCall discards the resources of the current activation.
The call algorithms remove the logical context only after the result is
known. In particular, Proxy.[[Call]] can use the current realm *before*
a callee installs its execution context. Retain the logical identifiers
but no code evaluation state, environment pointers or generator. -/
def releaseTop : ContextStack → ContextStack
  | [] => []
  | c :: rest => {realm := c.realm, function := c.function, origin := c.origin} :: rest

def prepareForTailCall : Program Unit := do
  let stack ← Program.issue .contexts
  Program.issue (.replaceContexts (releaseTop stack))

theorem withContext_restores (δ : Dispatch) (h h' : Heap) (ctx : ExecutionContext)
    (p : Program α) (res : Outcome α)
    (body : Runs δ {h with contexts := ctx :: h.contexts} p h' res) :
    Runs δ h (withContext ctx p) {h' with contexts := h.contexts} res := by
  refine .step .contexts (.step .replaceContexts ?_)
  apply Runs.bind_normal body.capture
  exact .step .replaceContexts .done

theorem builtin_preserves_origin (r : Realm) (o : ObjectId) (stack : ContextStack) :
    getActiveScriptOrModule ({realm := r, function := some o} :: stack)
      = getActiveScriptOrModule stack := rfl

end Ecma262.Runtime
