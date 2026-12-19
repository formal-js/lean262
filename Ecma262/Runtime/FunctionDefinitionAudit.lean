module

public import Ecma262.Runtime.FunctionDefinitionAudit.Bindings

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar ScriptSyntax

variable {k : Kind} {d : Definition k} {r initial : Realm} {opts : Options} {cfg : Config}
    {host : Host} {policy : Option Sort.Policy} {h final : Heap} {ctx : ExecutionContext}
    {path : List Nat} {name : Option JSString} {program : ScriptBody} {t : OrdinaryFunctionSyntax}

/-- Surface syntax determines the source text and closure representation.
Checks on the separate subtrees remain premises. Duplicate parameter,
directive, conflicting declaration, super and await checks at the
definition itself are conclusions. -/
theorem translated (parsed : ASI.RefinedText c k.goal args source node)
    (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) :
    ∃ d : Definition k, node = d.node ∧ Valid d ∧
      (d.tree cfg path).source = sourceText node.span ∧
      (d.tree cfg path).asynchronous = k.async ∧
      (∀ name program, Operands d r opts cfg path name program →
        ∃ ps, ParameterAudit.Metadata .FormalParameters d.formals ps ∧
          SourceCode.checkFunction cfg node =
            (if d.conflict cfg ps program then .error .syntaxError else .ok ()) ∧
          translateBody r cfg opts node path =
            (if d.conflict cfg ps program then .error .syntaxError else .ok (d.result cfg path name))) := by
  obtain ⟨d,rfl,valid⟩ := fromText (k := k) parsed
  exact ⟨d,rfl,valid,rfl,rfl,fun _ _ ops => valid.agreement parsed.complete ops⟩

theorem accepted (valid : Valid d) (complete : fullyRefined d.node = true)
    (operands : Operands d r opts cfg path name program)
    (checked : SourceCode.checkFunction cfg d.node = .ok ()) :
    translateBody r cfg opts d.node path = .ok (d.result cfg path name) := by
  obtain ⟨_,_,static,translation⟩ := valid.agreement complete operands
  rw [static] at checked
  split at checked <;> first | contradiction | rwa [ite_eq_right (by assumption)] at translation

theorem declared (valid : Valid d) (complete : fullyRefined d.node = true)
    (operands : Operands d r opts cfg path name program)
    (checked : SourceCode.checkFunction cfg d.node = .ok ()) (decl : k.decl = true)
    (top : h.contexts.head? = some ctx) (env : EnvId) (priv : Option PrivateEnv) :
    ∃ b make, translateBody r cfg opts d.node path = .ok (.body b) ∧
      functionsToInitialize (b.variables.map IR.VarDecl.denote) =
        [(name.getD syntheticDefault,make.instantiate)] ∧
      blockDecls b = [.function (name.getD syntheticDefault) make] ∧
      (Runs (ecmaDispatch initial opts host policy) h (make.instantiate env priv) final out ↔
        ∃ fn, Built h ctx (d.tree cfg path) (.inl (.str (name.getD moduleDefault))) env priv fn final ∧
          out = .ok fn) := by
  have result := accepted valid complete operands checked
  rw [Definition.result,decl] at result
  exact ⟨_,factoryDecl (d.tree cfg path) name,result,rfl,rfl,declaration_iff top _ _ _ _⟩

def Evaluated (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (outer : EnvId) (name : Option JSString) (fn : ObjectId) (final : Heap) : Prop :=
  match name with
  | none => Built h ctx t (.inl (.str JSString.empty)) outer ctx.privateEnv fn final
  | some s => Recursive h ctx t outer s fn final

theorem evaluation (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some outer)
    (t : OrdinaryFunctionSyntax) (name : Option JSString) :
    Runs (ecmaDispatch initial opts host policy) h ((functionExpression t name).eval r) final out ↔
      ∃ fn, Evaluated h ctx t outer name fn final ∧ out = .ok (.value (.object fn)) := by
  have make (after : Heap) (answer : Outcome Value) :
      Runs (ecmaDispatch initial opts host policy) h
          (instantiateOrdinaryFunctionExpression t name) after answer ↔
        ∃ fn, Evaluated h ctx t outer name fn after ∧ answer = .ok (.object fn) := by
    cases name
    · exact anonymous_iff top scope t none
    · exact named_iff top scope t _
  constructor
  · intro run
    obtain ⟨_,_,instantiate,ret⟩ := Conventions.steps_iff.mp run
    obtain ⟨fn,built,rfl⟩ := (make _ _).mp instantiate
    cases ret
    exact ⟨fn,built,rfl⟩
  · rintro ⟨fn,built,rfl⟩
    exact Conventions.steps_iff.mpr ⟨_,_,(make _ _).mpr ⟨fn,built,rfl⟩,.done⟩

theorem expression (valid : Valid d) (complete : fullyRefined d.node = true)
    (operands : Operands d r opts cfg path name program)
    (checked : SourceCode.checkFunction cfg d.node = .ok ()) (expr : k.decl = false)
    (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some outer) :
    ∃ x : Syntax.Expr, translateBody r cfg opts d.node path = .ok (.expr x) ∧
      x.functionDefinition = true ∧ x.isAnonymousFunctionDefinition = name.isNone ∧
      x.hasName = name.isSome ∧
      (Runs (ecmaDispatch initial opts host policy) h (x.eval r) final out ↔
        ∃ fn, Evaluated h ctx (d.tree cfg path) outer name fn final ∧ out = .ok (.value (.object fn))) := by
  have result := accepted valid complete operands checked
  rw [Definition.result,expr] at result
  obtain ⟨a,b,c⟩ := expression_kind (d.tree cfg path) name
  exact ⟨_,result,a,b,c,evaluation top scope _ _⟩

theorem inferred (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some outer)
    (r : Realm) (identifier : JSString) :
    Runs (ecmaDispatch initial opts host policy) h
      (AssignmentRhs.evaluate r (some identifier) ((functionExpression t none).rhs r)) final out ↔
      ∃ fn, Built h ctx t (.inl (.str identifier)) outer ctx.privateEnv fn final ∧
        out = .ok (.object fn) :=
  anonymous_iff top scope t (some (.inl (.str identifier)))

/-- The call dispatcher recovers the code and formal metadata selected
when the function definition was translated. Legacy declaration sites
are attached only at the subsequent compileFunction step. -/
theorem Properties.dispatch (valid : Valid d) (complete : fullyRefined d.node = true)
    (operands : Operands d ctx.realm opts cfg path name program)
    (checked : SourceCode.checkFunction cfg d.node = .ok ())
    (observed : Properties h ctx (d.tree cfg path) env priv fn s final cell)
    (restored : (slots h ctx (d.tree cfg path) false env priv).config ctx.realm = d.inner cfg)
    (legacy : withLegacySites (d.inner cfg) opts d.body (1::path) program = .ok body)
    (recv : Value) (args : List Value) :
    ∃ ps, ParameterAudit.Metadata .FormalParameters d.formals ps ∧
      cell.base.own lengthKey =
        some ⟨.data (.number (Number.ofInt (ParameterAudit.count ps))) false,false,true⟩ ∧
      (ecmaDispatch initial opts host policy).body final.contexts fn cell (.call recv args) =
        some (ordinaryCall ctx.realm fn (slots h ctx (d.tree cfg path) false env priv)
          ⟨ps,body.denote ctx.realm⟩ recv args) := by
  obtain ⟨ps,facts,_,compiled⟩ := valid.reenter complete ctx h env priv restored operands checked
  rw [legacy] at compiled
  replace compiled : compileFunction ctx.realm (slots h ctx (d.tree cfg path) false env priv) opts =
      .ok ⟨ps,body.denote ctx.realm⟩ := by
    simp only [compileFunction,compiled]; rfl
  refine ⟨ps,facts,?_,?_⟩
  · rw [← facts.length]; exact observed.length
  · simp only [ecmaDispatch,observed.captured,functionBody,observed.realm,compiled]
    rfl

theorem Properties.async_nonconstructor
    (observed : Properties h ctx t env priv fn s final cell)
    (async : t.asynchronous = true) (args : List Value) (target : ObjectId) :
    ¬ Runs (ecmaDispatch initial opts host policy) final (invoke fn (.construct args target))
        after answer := by
  intro run
  obtain ⟨_,_,found,method,_⟩ := Conventions.method_iff.mp run
  rw [observed.found] at found
  cases found
  simp only [ecmaDispatch,observed.captured,functionBody,observed.constructorFlag,async] at method
  contradiction

end Ecma262.Runtime.FunctionDefinitionAudit
