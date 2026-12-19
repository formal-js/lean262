module

public import Ecma262.Runtime.GeneratorDefinitionAudit.Checks
public import Ecma262.Runtime.GeneratorDefinitionAudit.Expression

@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {opts : Options} {host : Host} {policy : Option Sort.Policy}
    {h final : Heap} {ctx : ExecutionContext} {outer : EnvId}
    {cfg : Config} {path : List Nat} {node : Node} {k : Kind} {p : Parts}
    {params : List Parameter} {program : ScriptBody}

def Produced (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (outer : EnvId) (name : Option JSString) (final : Heap) (fn : ObjectId) : Prop :=
  match name with
  | none => Created h ctx t outer ctx.privateEnv (inferredName none) final fn
  | some id => Named h ctx t outer id final fn

theorem expression_iff (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some outer)
    (t : OrdinaryFunctionSyntax) (name : Option JSString) :
    Runs (ecmaDispatch initial opts host policy) h ((expression t name).eval r) final out ↔
      ∃ fn, Produced h ctx t outer name final fn ∧ out = .ok (.value (.object fn)) := by
  have step (mid : Heap) (ans : Outcome Value) :
      Runs (ecmaDispatch initial opts host policy) h
        (instantiateGeneratorFunctionExpression t name) mid ans ↔
        ∃ fn, Produced h ctx t outer name mid fn ∧ ans = .ok (.object fn) := by
    cases name with
    | none => exact anonymous_iff top lexical t none
    | some id => exact named_iff top lexical t id
  change Runs _ _ (Program.bind (instantiateGeneratorFunctionExpression t name)
    (fun v => .done (Operand.value v))) _ _ ↔ _
  constructor
  · intro ran
    obtain ⟨_,_,first,ret⟩ := Conventions.steps_iff.mp ran
    obtain ⟨fn,made,rfl⟩ := (step _ _).mp first
    cases ret
    exact ⟨fn,made,rfl⟩
  · rintro ⟨fn,made,rfl⟩
    exact Conventions.steps_iff.mpr ⟨_,_,(step _ _).mpr ⟨fn,made,rfl⟩,.done⟩

theorem Layout.translation (layout : Layout k node p)
    (ready : runtimeCoversReady node = true) (child : Child r opts cfg path p params program) :
    translateBody r cfg opts node path = .ok piece ↔
      Compilable cfg k p program ∧ piece = result k (p.syntaxTree k cfg node path) p.name := by
  unfold translateBody
  simp only [ready,Bool.not_true,Bool.false_eq_true,ite_false,layout.compile child,
    ← layout.compilable]
  cases check cfg node p program <;> simp [Except.map,eq_comm]

/-- The compiled declaration both records the binding and supplies its
instantiation program. In a default export with no identifier the local
binding is *default*, but the function's name is "default". -/
theorem Layout.declaration_run {id : JSString} (layout : Layout k node p) (form : k.declaration = true)
    (ready : runtimeCoversReady node = true) (child : Child r opts cfg path p params program)
    (top : h.contexts.head? = some ctx) (scope : EnvId) (priv : Option PrivateEnv) :
    (∃ body factory, translateBody r cfg opts node path = .ok (.body body) ∧
      body.code = .empty ∧ body.lexical = [] ∧ body.variables = [.function id factory] ∧
      Runs (ecmaDispatch initial opts host policy) h (factory.instantiate scope priv) final out) ↔
    Compilable cfg k p program ∧ id = p.name.getD syntheticDefault ∧
      ∃ fn, Created h ctx (p.syntaxTree k cfg node path) scope priv
        (.inl (.str (p.name.getD (lit "default")))) final fn ∧ out = .ok fn := by
  simp only [layout.translation ready child,result,form,ite_true,Piece.body.injEq]
  constructor
  · rintro ⟨_,_,⟨passes,rfl⟩,_,_,decl,ran⟩
    cases decl
    exact ⟨passes,rfl,(declaration_iff top _ _ _ _).mp ran⟩
  · rintro ⟨passes,rfl,made⟩
    exact ⟨_,_,⟨passes,rfl⟩,rfl,rfl,rfl,(declaration_iff top _ _ _ _).mpr made⟩

theorem Layout.expression_run (layout : Layout k node p) (form : k.declaration = false)
    (ready : runtimeCoversReady node = true) (child : Child r opts cfg path p params program)
    (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some outer) :
    (∃ expr, translateBody r cfg opts node path = .ok (.expr expr) ∧
      Runs (ecmaDispatch initial opts host policy) h (expr.eval r) final out) ↔
    Compilable cfg k p program ∧ ∃ fn,
      Produced h ctx (p.syntaxTree k cfg node path) outer p.name final fn ∧
        out = .ok (.value (.object fn)) := by
  simp only [layout.translation ready child,result,form,Bool.false_eq_true,ite_false,Piece.expr.injEq]
  constructor
  · rintro ⟨_,⟨passes,rfl⟩,ran⟩
    exact ⟨passes,(expression_iff top lexical _ _).mp ran⟩
  · rintro ⟨passes,made⟩
    exact ⟨_,⟨passes,rfl⟩,(expression_iff top lexical _ _).mpr made⟩

/-- NamedEvaluation is available precisely when no explicit identifier
was supplied. The name may be a String, Symbol or Private Name. -/
theorem Layout.inferred_run (layout : Layout k node p) (form : k.declaration = false)
    (ready : runtimeCoversReady node = true) (child : Child r opts cfg path p params program)
    (top : h.contexts.head? = some ctx) (lexical : ctx.lexical = some outer) (hint : FunctionName) :
    (∃ expr factory, translateBody r cfg opts node path = .ok (.expr expr) ∧
      expr.named r = some factory ∧ Runs (ecmaDispatch initial opts host policy) h
        (factory hint) final out) ↔
    Compilable cfg k p program ∧ p.name = none ∧ ∃ fn,
      Created h ctx (p.syntaxTree k cfg node path) outer ctx.privateEnv hint final fn ∧
        out = .ok (.object fn) := by
  simp only [layout.translation ready child,result,form,Bool.false_eq_true,ite_false,Piece.expr.injEq]
  constructor
  · rintro ⟨_,factory,⟨passes,rfl⟩,name,ran⟩
    cases e : p.name <;> rw [e] at name
    · cases name
      exact ⟨passes,rfl,(anonymous_iff top lexical _ _).mp ran⟩
    · contradiction
  · rintro ⟨passes,absent,made⟩
    rw [absent]
    exact ⟨_,_,⟨passes,rfl⟩,rfl,(anonymous_iff top lexical _ _).mpr made⟩

end Ecma262.Runtime.GeneratorDefinitionAudit
