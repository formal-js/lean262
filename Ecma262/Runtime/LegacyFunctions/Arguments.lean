module

public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.LegacyFunctions.Arguments
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def name := lit "arguments"

variable {h : Heap} {δ : Dispatch} {ctx : ExecutionContext} {vars block : EnvId}
  {path : List Nat} {d : Declarative} {env : Environment} {wrap : Declarative → Environment}
  {fn : ObjectId}

/-- The numbered steps compare against the formal names. The separate
list of parameter bindings can include an implicit arguments object. -/
theorem activate_implicit (params instantiated : List JSString) (absent : params.contains name = false) :
    functionInstantiation vars params instantiated [⟨path,name⟩] = activate [path] := by
  unfold functionInstantiation
  simp [name] at absent
  simp [name, absent]
  rfl

theorem shadowed :
    functionInstantiation vars [name] [] [⟨path,name⟩] = activate [] := by rfl

def changed (h : Heap) (id : EnvId) (e : Environment) : Heap :=
  {h with envs := fun i => if i = id then some e else h.envs i, envsBounded := h.envsBounded.update id e}

theorem read (found : h.envs block = some (.declarative d))
    (bound : d.bindings name = some ⟨kind,some (.object fn)⟩) :
    Runs δ h (getBindingValue block name false) h (.ok (.object fn)) := by
  refine .loop (.stop (.step (.readEnv found) ?_)) .done
  simp only [Program.bind,bindingTarget,bound]
  exact .step .resolve .done

theorem copy (top : h.contexts.head? = some ctx) (active : ctx.legacyFunctions.contains path)
    (varEnv : ctx.variableEnv = some vars) (lexical : ctx.lexical = some block)
    (found : h.envs block = some (.declarative d))
    (bound : d.bindings name = some ⟨kind,some (.object fn)⟩)
    (outer : h.envs vars = some env)
    (target : bindingTarget name env = .localPart part wrap)
    (update : part.setMutable name (.object fn) false = .ok updated) :
    Runs δ h (evaluate path name) (changed h vars (wrap updated)) (.ok (.normal none)) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,active,varEnv,lexical]
  refine .step .resolve (.step .resolve ?_)
  apply Runs.bind_normal (read found bound)
  apply Runs.bind_normal (a := ()) (h' := changed h vars (wrap updated))
  · refine .step (.readEnv outer) ?_
    simp only [Program.bind,target,update,Program.fromResult]
    exact .step (.writeEnv outer) .done
  exact .done

/-- With no separate variable environment, the function's existing
mutable arguments binding changes value. Its binding attributes and
the rest of the environment survive unchanged. -/
theorem replace_implicit {f : FunctionEnv} {args : ObjectId}
    (top : h.contexts.head? = some ctx) (active : ctx.legacyFunctions.contains path)
    (varEnv : ctx.variableEnv = some vars) (lexical : ctx.lexical = some block)
    (found : h.envs block = some (.declarative d))
    (bound : d.bindings name = some ⟨kind,some (.object fn)⟩)
    (outer : h.envs vars = some (.function f))
    (implicitObj : f.bindings name = some ⟨.mutableBinding false,some (.object args)⟩) :
    Runs δ h (evaluate path name)
      (changed h vars (.function {f with
        toDeclarative := f.toDeclarative.put name (some ⟨.mutableBinding false,some (.object fn)⟩)}))
        (.ok (.normal none)) := by
  refine copy top active varEnv lexical found bound outer (part := f.toDeclarative)
    (wrap := fun d => .function {f with toDeclarative := d}) rfl ?_
  simp [Declarative.setMutable,implicitObj]

/-- A parameter expression creates a distinct variable environment.
Where there is no var declaration for arguments, the non-strict
SetMutableBinding creates a deletable binding in that environment. -/
theorem separate_variables {v : Declarative}
    (top : h.contexts.head? = some ctx) (active : ctx.legacyFunctions.contains path)
    (varEnv : ctx.variableEnv = some vars) (lexical : ctx.lexical = some block)
    (found : h.envs block = some (.declarative d))
    (bound : d.bindings name = some ⟨kind,some (.object fn)⟩)
    (outer : h.envs vars = some (.declarative v))
    (empty : v.bindings name = none) :
    Runs δ h (evaluate path name)
      (changed h vars (.declarative (v.put name
        (some ⟨.mutableBinding true,some (.object fn)⟩)))) (.ok (.normal none)) := by
  refine copy top active varEnv lexical found bound outer (part := v)
    (wrap := Environment.declarative) rfl ?_
  simp [Declarative.setMutable,empty]

theorem explicit_parameter (top : h.contexts.head? = some ctx)
    (inactive : ctx.legacyFunctions.contains path = false) :
    Runs δ h (evaluate path name) h (.ok (.normal none)) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,inactive]
  exact .done

end Ecma262.Runtime.LegacyFunctions.Arguments
