module

public import Ecma262.Runtime.StatementAudit.Conditional.Descent
public import Ecma262.Runtime.StatementAudit.Hoistable.Operands

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {cfg c : Config} {n y x : Node} {root s t : Site}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat} {k : NT} {i : Nat}

/-- Remaining translation obligations in the conditional tree. Only an
actual nonempty function body requires a body translation. Parameter
operands consist of patterns and initializers. -/
structure NestedReady (r : Realm) (opts : Options) (n _y : Node) (root : Site) (_k : NT) : Prop where
  tests : ∀ s, Below r n root s → Target r n s → TestReady r opts n s
  functions : ∀ s, Below r n root s → Target r n s →
    ∀ i, i = 4 ∨ i = 6 → ∀ ts ρ xs, Visit r n s i (.production .FunctionDeclaration ts ρ xs) →
    ρ .Default = false → Permitted (config r (base r) n) →
    ∀ name, boundNames (.production .FunctionDeclaration ts ρ xs) = .ok [name] →
    ∀ d : Hoistable.Form, Node.production .FunctionDeclaration ts ρ xs = d.node → d.Good →
    Hoistable.Static (config r (base r) n) d name →
    Hoistable.operands r opts (d.inner (config r (base r) n)) (0::i::s.path) d.parameters ∧
    ((¬ ∃ us σ, d.code.children = [.production .FunctionStatementList us σ []]) →
      Hoistable.BodyReady r opts (config r (base r) n) (i::s.path) d)
  expressions : ∀ s, Below r n root s → ∀ i x t, Step r n s i x t →
    t.tree.symbol = some .ExpressionStatement ∨ t.tree.symbol = some .ThrowStatement →
    ChildrenReady r opts (config r (base r) n) t.tree.children t.path
  other : ∀ s, Below r n root s → ∀ i x t, Step r n s i x t → ∀ k ∈ pending,
    t.tree.symbol = some k → k ≠ .IfStatement → k ∉ simpleKinds →
    StatementReady r opts (config r (base r) n) x (i::s.path)

theorem simple (p : Step r n s i x t) (sym : t.tree.symbol = some k) (kind : k ∈ simpleKinds)
    (ready : ChildrenReady r opts cfg t.tree.children t.path) :
    StatementReady r opts cfg x (i::s.path) := by
  obtain ⟨_,_,_,leaf⟩ := p.focus.actual sym
  have path := p.focus.immediatePath (List.mem_append_left _ kind) leaf
  have h := p.origin
  rw [leaf] at h ready
  obtain ⟨a,op⟩ := (h.simple kind).action ready
  refine ⟨plain a,by rw [p.focus.compile_eq,leaf,p.focus.not_tail rfl]; exact op.compiled,?_,rfl,rfl⟩
  cases path with
  | base => contradiction
  | stmt =>
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> rfl

theorem statement (p : Step r n s i x t) (sym : t.tree.symbol = some .IfStatement)
    (proof : Result r opts cfg t) : StatementReady r opts cfg x (i::s.path) := by
  obtain ⟨vs,names,part,done,eq,_,br,ct,_⟩ := proof
  have scope := (p.focus.vars sym (by decide) names).2
  refine ⟨part,by rw [p.focus.compile_eq,p.focus.not_tail rfl,done],?_,br,ct⟩
  unfold varDeclaredNames
  rw [show scopes x = _ from scope]
  exact eq

theorem functions (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : NestedReady r opts n y root .IfStatement)
    (h : Below r n root s) (site : Target r n s) : FunctionReady r opts n s := by
  intro i index ts ρ xs v named allowed name bound
  apply Hoistable.children_of_operands ok v.found v.inherited
  intro d eq good id stat
  have same : name = id := by
    rw [eq,stat.bound] at bound
    cases bound
    rfl
  subst id
  obtain ⟨params,body⟩ := ready.functions s h site i index ts ρ xs v named allowed name
    bound d eq good stat
  refine ⟨params,?_⟩
  by_cases empty : ∃ us σ, d.code.children = [.production .FunctionStatementList us σ []]
  · exact Hoistable.empty_body empty
  · exact body empty

theorem recursively {s : Site} (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y root .IfStatement) (ready : NestedReady r opts n y root .IfStatement)
    (h : Below r n root s) : Ready r opts n y s .IfStatement := by
  have site := h.target (target req)
  refine ⟨ready.tests _ h site,?_,functions ok ready h site⟩
  intro i index ts ρ xs v
  obtain ⟨t,p⟩ := descend site index v
  obtain ⟨_,_,_,k,m,sym⟩ := p.focus.location
  by_cases eq : k = .IfStatement
  · subst k
    have next := recursively ok req ready (.more h p sym)
    have child := p.nested sym
    exact statement p sym (assemble ok child next.test (branches ok child next))
  by_cases good : k ∈ simpleKinds
  · apply simple p sym good
    by_cases trivial : k = .EmptyStatement ∨ k = .DebuggerStatement
    · obtain ⟨_,_,_,e⟩ := p.focus.actual sym
      have child := p.origin
      rw [e] at child ⊢
      exact (child.simple good).vacuous trivial
    · apply ready.expressions s h i _ t p
      rw [sym]
      simp [simpleKinds] at good
      grind
  obtain ⟨ct,br,ret⟩ := noJumps ok req h p sym
  apply ready.other s h i _ t p k _ sym eq good
  simp [pending,m,ct,br,ret]
  simp [simpleKinds] at good
  grind
termination_by sizeOf s.tree
decreasing_by exact p.smaller

theorem local_of_nested (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y root k) (kind : k = .IfStatement)
    (ready : NestedReady r opts n y root k) :
    Local r opts (config r (base r) n) y root := by
  subst k
  exact local_of_ready ok req rfl (recursively ok req ready .top)

end Ecma262.Runtime.StatementAudit.Conditional
