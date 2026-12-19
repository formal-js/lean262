module

public import Ecma262.Runtime.ExpressionCoverage.Directive.Arrow
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Compiler
public import Ecma262.Grammar.Labels.Weakening

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar SourceCode AnnexC StrictMode ArrowAudit
open ParameterAudit (Frame)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : NT} {x n head params b : Node} {src : Source}
    {addr : List Nat} {ts l u : Grammar.Stream}
    {ρ : Env} {f : Frame} {cfg : Config} {async : Bool}

private def admissible (test : Node → Bool) (b : Node) : Bool :=
  match b.children with
  | [.production .ExpressionBody ..] => true
  | [_,code,_] => test code
  | _ => false

/-- Concise expressions and blocks of supported statements and declarations.
The independent source checks still apply to bindings and directives. -/
def arrows : Node → Bool
  | .production .ArrowFunction _ _ [_,_,b]
  | .production .AsyncArrowFunction _ _ [_,_,b]
  | .production .AsyncArrowFunction _ _ [_,_,_,b] => admissible (body Nested.accepts) b
  | _ => false

private theorem widen (b : Node) (ok : admissible Directive.body b = true) :
    admissible (body Nested.accepts) b = true := by
  unfold admissible at *
  split at ok <;> first | contradiction | rfl | exact Nested.included (includes_series ok)

theorem old_arrow (h : Directive.arrows x = true) : arrows x = true := by
  unfold Directive.arrows at h
  split at h <;> first | contradiction | exact widen _ h

namespace Arrows

theorem block_test (yes : arrows x = true)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    body Nested.accepts (f.node (blockGoal (k == .AsyncArrowFunction))) = true := by
  cases form <;> exact yes

private theorem inherited (p : Input ctx k x)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u))
    (off : hasUseStrictDirective (block (k == .AsyncArrowFunction) ts ρ l f u) = false) :
    Input ctx (blockGoal (k == .AsyncArrowFunction)) (f.node (blockGoal (k == .AsyncArrowFunction))) := by
  have mem : block (k == .AsyncArrowFunction) ts ρ l f u ∈ x.children := by
    cases form <;> simp [Node.children]
  have fresh := form.strictMode.1.trans off
  have valid : Valid ctx (block (k == .AsyncArrowFunction) ts ρ l f u) := by
    apply p.valid.child mem
    intro rest
    simp only [childStrict,fresh,Bool.false_and,Bool.or_false]
    cases form <;> cases ctx.cfg.strict <;> rfl
  refine ⟨Arrow.generatedBlock p form,valid.child (.tail _ (.head _)) ?_⟩
  intro rest; cases k == .AsyncArrowFunction <;> cases ctx.cfg.strict <;> rfl

theorem braces (p : Input ctx k x) (s : Directive.Supply ctx x)
    (perm : Nested.Site ctx x)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u))
    (test : body Nested.accepts (f.node (blockGoal (k == .AsyncArrowFunction))) = true) (path : List Nat) :
    ∃ code, Arrow.Block ctx (inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u))
      path (k == .AsyncArrowFunction) (f.node (blockGoal (k == .AsyncArrowFunction))) code := by
  have kind : blockGoal (k == .AsyncArrowFunction) ∈ FunctionBody.kinds := by
    cases k == .AsyncArrowFunction <;> decide
  cases directive : hasUseStrictDirective (block (k == .AsyncArrowFunction) ts ρ l f u) with
  | false =>
    have eq : inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u) = ctx.cfg := by
      simp [inner,directive]
    rw [eq]
    obtain ⟨_,run,lex,vars,brk,cont⟩ := compile_body (Nested.supplied s perm)
      (FunctionBody.Braces.position form) (inherited p form directive) kind test
      (1::1::path) (ctx.cfg.strict && !(k == .AsyncArrowFunction))
    exact ⟨_,run,lex,vars,brk,cont⟩
  | true =>
    have eq : inner ctx.cfg (block (k == .AsyncArrowFunction) ts ρ l f u) =
        (Classes.strict ctx).cfg := by simp [inner,directive,Classes.strict]
    rw [eq]
    have seen : Directive.Enters x (f.node (blockGoal (k == .AsyncArrowFunction))) :=
      Directive.Arrows.code_path form directive
    have sub : Input (Classes.strict ctx) (blockGoal (k == .AsyncArrowFunction))
        (f.node (blockGoal (k == .AsyncArrowFunction))) := Directive.input s p.valid seen rfl
    obtain ⟨_,run,lex,vars,brk,cont⟩ := compile_body (Nested.supplied (Directive.Supply.inherited (Directive.innerSupply s seen)) (perm.enter seen))
      (.self _) sub kind test (1::1::path) ((Classes.strict ctx).cfg.strict && !(k == .AsyncArrowFunction))
    exact ⟨_,run,lex,vars,brk,cont⟩

/-- Transfer the checked label scopes to a loose translation. A
directive on this arrow remains strict in either traversal. -/
theorem stat (p : Input ctx k x)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x) (loose : ctx.cfg.strict = false)
    (aligned : Flow.Aligned ctx .script)
    (checked : checkFunction ctx.cfg x = .ok ()) : Arrow.Static ctx x := by
  refine ⟨checked,?_⟩
  intro j hd ps y form
  have same : k = j := by
    have actual : x.symbol = some j := by cases form <;> rfl
    exact Option.some.inj (p.tag.symm.trans actual)
  subst j
  cases form.bodyForm with
  | expr => cases k == .AsyncArrowFunction <;> exact ⟨rfl,rfl⟩
  | block =>
    obtain ⟨strict,q⟩ := Classes.mode_at found (scriptIsStrict n) false
    obtain ⟨labels,scope⟩ := Arrow.block_checks p ok found q form
    refine ⟨validLabelsFor_weaken labels ?_ ?_ ?_,scope⟩
    · simp only [inner,loose,Bool.or_false]
      intro on; exact Bool.or_eq_true_iff.mpr (.inl on)
    · unfold Flow.Aligned at aligned; rw [aligned]; rfl
    · unfold Flow.Aligned at aligned; rw [aligned]; rfl

end Arrows

theorem arrow (p : Input ctx k x) (s : Directive.Supply ctx x)
    (perm : Nested.Site ctx x) (yes : arrows x = true) : Arrow.Operands ctx x := by
  constructor
  · exact fun _ _ _ _ form => Directive.Arrows.parameters s p.valid form
  · intro j hd ps ts ρ l f u form _ path
    have same : k = j := by
      have actual : x.symbol = some j := by cases form <;> rfl
      exact Option.some.inj (p.tag.symm.trans actual)
    subst j
    exact Arrows.braces p s perm form (Arrows.block_test yes form) path

theorem arrow_loose (p : Input ctx k x) (m : k ∈ Arrow.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (loose : ctx.cfg.strict = false)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (checked : checkFunction ctx.cfg x = .ok ())
    (s : Directive.Supply ctx x) (yes : arrows x = true) : Typed ctx x := by
  have mod : ctx.cfg.moduleGoal = false := by rw [aligned]; rfl
  have more := arrow p s
      (Nested.scriptSite ok found (.inl loose) aligned) yes
  exact Arrow.typed p m ⟨Arrows.stat p ok found loose aligned checked,
    fun _ _ _ _ form path => Directive.Arrows.header (ctx := ctx) ok found loose mod checked form
      (more.parameters _ _ _ _ form path),
    fun _ _ _ _ _ _ _ _ form => Arrow.concise s.smaller form,more.braces⟩

theorem arrow_script (p : Input ctx k x) (m : k ∈ Arrow.kinds)
    (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Directive.Supply ctx x) (yes : arrows x = true) : Typed ctx x :=
  Arrow.typed_script p m ok found query aligned s.smaller
    (arrow p s
      (Nested.scriptSite ok found (.inr query) aligned) yes)

theorem arrow_module (p : Input ctx k x) (m : k ∈ Arrow.kinds)
    (ok : Accepted .module (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath true n addr = some ctx.cfg.strict)
    (aligned : ctx.cfg = {Entry.config .module (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (s : Directive.Supply ctx x) (yes : arrows x = true) : Typed ctx x :=
  Arrow.typed p m (Arrow.ready_module p m ok found query aligned s.smaller
    (arrow p s
      (Nested.moduleSite ok found aligned) yes))

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
