module

public import Ecma262.Runtime.StatementAudit.Conditional.Nested
public import Ecma262.Runtime.StatementAudit.Hoistable.Empty
public import Ecma262.Runtime.StatementAudit.Expression

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {n y x z : Node} {root s t : Site} {k : NT} {i j : Nat}

theorem tests (ok : Accepted .script (sourceFeatures r opts) src n)
    (children : ExprChildren r opts n s) : TestReady r opts n s := by
  intro ts ρ xs v
  have valid := valid_script ok v.found v.inherited
  exact (children _ (List.mem_of_getElem? v.child) ⟨v.original.retained rfl,valid⟩).expression _ _

private theorem Step.inheritMode (p : Step r n s i x t)
    (kind : k = .ExpressionStatement ∨ k = .ThrowStatement)
    (sym : t.tree.symbol = some k) (pos : t.tree.children[j]? = some z) :
    Inherit n (j::t.path) z := by
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,p.here.2,List.singleton_append]
  obtain ⟨_,_,_,eq⟩ := p.focus.actual sym
  rw [eq] at pos ⊢
  simp only [StrictMode.atPath,pos]
  rcases kind with rfl|rfl <;> cases outer <;> cases z <;> rfl

theorem Step.expressions (ok : Accepted .script (sourceFeatures r opts) src n)
    (p : Step r n s i x t)
    (which : t.tree.symbol = some .ExpressionStatement ∨ t.tree.symbol = some .ThrowStatement)
    (ready : ExprChildren r opts n t) :
    ChildrenReady r opts (config r (base r) n) t.tree.children t.path := by
  obtain ⟨_,_,_,k,m,sym⟩ := p.focus.location
  rw [sym] at which
  simp only [Option.some.injEq] at which
  intro j z pos tag
  have mem := List.mem_of_getElem? pos
  have valid := valid_script ok (path := j::t.path)
    (by rw [List.reverse_cons]; exact occurrence_child p.here.1 pos)
    (p.inheritMode which sym pos)
  apply Typed.expression (ctx := ExpressionCoverage.script r opts n) (ready z mem ⟨?_,valid⟩)
  obtain ⟨_,_,_,eq⟩ := p.focus.actual sym
  have h := p.origin
  rw [eq] at h mem
  have layout := h.layout m (by rcases which with rfl|rfl <;> decide)
  apply Called.retained _ tag
  cases z with
  | terminal => contradiction
  | production => exact layout.calls _ mem _ _ _ _ rfl
  | token =>
    have simple := h.simple (by rcases which with rfl|rfl <;> decide)
    cases simple <;> simp [Node.children] at mem

/-- Locations at which an expression translation is needed. Each test
is at child two of its conditional. An expression or throw statement
contributes its own operand at a different path. -/
inductive ExpressionSite (r : Realm) (n : Node) (root : Site) : Site → Prop where
  | condition {s : Site} (h : Below r n root s) (site : Target r n s) : ExpressionSite r n root s
  | statement {s t : Site} {i : Nat} {x : Node}
      (h : Below r n root s) (p : Step r n s i x t)
      (kind : t.tree.symbol = some .ExpressionStatement ∨ t.tree.symbol = some .ThrowStatement) :
      ExpressionSite r n root t

/-- All expression obligations use the common grammar and early-error
input of the expression coverage proof. Empty declarations with ordinary
identifier parameters impose no separate translation hypothesis. -/
structure TypedReady (r : Realm) (opts : Options) (n _y : Node) (root : Site) (_k : NT) : Prop where
  expressions : ∀ t, ExpressionSite r n root t → ExprChildren r opts n t
  functions : ∀ s, Below r n root s → Target r n s →
    ∀ i, i = 4 ∨ i = 6 → ∀ ts ρ xs, Visit r n s i (.production .FunctionDeclaration ts ρ xs) →
    ρ .Default = false → Permitted (config r (base r) n) →
    ∀ name, boundNames (.production .FunctionDeclaration ts ρ xs) = .ok [name] →
    ¬ Hoistable.Plain (.production .FunctionDeclaration ts ρ xs) →
    ∀ d : Hoistable.Form, Node.production .FunctionDeclaration ts ρ xs = d.node → d.Good →
    Hoistable.Static (config r (base r) n) d name →
    Hoistable.operands r opts (d.inner (config r (base r) n)) (0::i::s.path) d.parameters ∧
    ((¬ ∃ us σ, d.code.children = [.production .FunctionStatementList us σ []]) →
      Hoistable.BodyReady r opts (config r (base r) n) (i::s.path) d)
  other : ∀ s, Below r n root s → ∀ i x t, Step r n s i x t → ∀ k ∈ pending,
    t.tree.symbol = some k → k ≠ .IfStatement → k ∉ simpleKinds →
    StatementReady r opts (config r (base r) n) x (i::s.path)

theorem nested_of_typed (ok : Accepted .script (sourceFeatures r opts) src n)
    (ready : TypedReady r opts n y root k) : NestedReady r opts n y root k := by
  refine ⟨fun s h site => tests ok (ready.expressions _ (.condition h site)),?_,
    fun s h i x t p which =>
      p.expressions ok which (ready.expressions _ (.statement h p which)),ready.other⟩
  intro s h site i index ts ρ xs v off allowed name bound d eq good stat
  by_cases plain : Hoistable.Plain (.production .FunctionDeclaration ts ρ xs)
  · obtain ⟨params,body⟩ := Hoistable.plain_operands (path := i::s.path) plain d eq good name stat
    exact ⟨params,fun _ => body⟩
  · exact ready.functions s h site i index ts ρ xs v off allowed name bound plain d eq good stat

theorem local_of_typed (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y root k) (kind : k = .IfStatement)
    (ready : TypedReady r opts n y root k) :
    Local r opts (config r (base r) n) y root :=
  local_of_nested ok req kind (nested_of_typed ok ready)

end Ecma262.Runtime.StatementAudit.Conditional
