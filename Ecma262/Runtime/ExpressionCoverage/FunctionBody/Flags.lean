module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open ASI SourceAgreement.Localization Layouts

variable {c : Config} {k j : NT} {x y : Node} {ctx : Context}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node} {args : List Argument}

def same (ρ σ : Env) : Prop := ρ .Yield = σ .Yield ∧ ρ .Await = σ .Await

theorem same.trans {τ : Env} (a : same ρ σ) (b : same σ τ) : same ρ τ :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

/-- It suffices to check each of the two constant environments. A
grammar argument supplies a fixed bit or forwards exactly that bit. -/
private def forwards (c : Config) (args : List Argument) (param : Param) :=
  bindArgs c (fun _ => true) args param && !bindArgs c (fun _ => false) args param

private theorem forwards_eq (p : Param) (ok : forwards c args p = true) :
    bindArgs c ρ args p = ρ p := by
  unfold forwards bindArgs at ok
  unfold bindArgs
  split <;> simp_all

private def passes (c : Config) : Atom → Bool
  | .call j args => !((NT.Expression :: layers).contains j) ||
      (forwards c args .Yield && forwards c args .Await)
  | _ => true

private theorem table (m : k ∈ layers) (mem : row ∈ rows c k) :
    row.all (passes c) = true := by
  have check : (rows c k).all (·.all (passes c)) = true := by
    simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact List.all_eq_true.mp check _ mem

private theorem same_child (fits : Fits c ρ row xs) (refine : RefinesChildren c xs ys)
    (mask : List Bool) (ok : row.all (passes c) = true)
    (mem : .production j us σ ns ∈ LegacyAudit.restored mask ys)
    (m : j ∈ .Expression :: layers) : same σ ρ := by
  induction fits generalizing mask ys with
  | done => cases refine; contradiction
  | word _ _ ih | token _ ih =>
    cases refine with
    | cons first rest =>
      cases first
      cases mem with
      | tail _ h => exact ih rest _ ok h
  | @call nt args _ _ _ _ _ _ _ _ ih =>
    obtain ⟨on,other⟩ := Bool.and_eq_true_iff.mp ok
    cases refine with
    | cons first rest =>
      rw [LegacyAudit.restored] at mem
      rcases List.mem_cons.mp mem with eq|h
      · cases first <;> rw [LegacyAudit.production] at eq <;> cases eq
        all_goals
          change passes _ (.call _ _) = true at on
          simp [passes,m] at on
          exact ⟨forwards_eq _ on.1,forwards_eq _ on.2⟩
      · exact ih rest _ other h

theorem inherited (p : Retained c k (.production k ts ρ xs)) (m : k ∈ layers)
    (mem : .production j us σ ys ∈ xs) (child : j ∈ .Expression :: layers) :
    same σ ρ := by
  generalize eq : Node.production k ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨_,row,fit⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact same_child fit (StatementAudit.unchanged _) mask (table m row) mem child
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact same_child fit below mask (table m row) mem child
    | assignment _ _ context =>
      simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ =>
      simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at m
      contradiction

def generator (k : NT) := k == .GeneratorBody || k == .AsyncGeneratorBody
def asynchronous (k : NT) := k == .AsyncFunctionBody || k == .AsyncGeneratorBody

private theorem saved (m : k ∈ wrappers)
    (step : Refines c (.production k ts ρ [.production .FunctionBody us σ ys]) y)
    {bs es : Grammar.Stream} {τ ν : Env} {zs : List Node} {mask : List Bool}
    (eq : Node.production k bs τ [.production .FunctionBody es ν zs] = restoreSpans mask y) :
    ν = σ := by
  generalize h : [Node.production .FunctionBody us σ ys] = nodes at step
  cases step with
  | unchanged =>
    subst nodes
    rw [LegacyAudit.production,LegacyAudit.restored,LegacyAudit.production] at eq
    cases eq
    rfl
  | production below =>
    subst nodes
    cases below with
    | cons first rest =>
      cases rest
      cases first <;> rw [LegacyAudit.production,LegacyAudit.restored,LegacyAudit.production] at eq <;>
        cases eq <;> rfl
  | assignment _ _ context =>
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
  | _ => simp [wrappers] at m

theorem wrapper_flags (m : k ∈ wrappers)
    (p : Retained c k (.production k ts ρ [.production .FunctionBody us σ ys])) :
    σ .Yield = generator k ∧ σ .Await = asynchronous k := by
  generalize eq : Node.production k ts ρ [.production .FunctionBody us σ ys] = x at p
  cases p with
  | make lic step mask =>
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    all_goals
      obtain ⟨row,mem,fit⟩ := layout (by rfl) lic
      change row ∈ [_] at mem
      cases List.mem_singleton.mp mem
      cases fit with
      | call _ _ last =>
        cases last
        rw [saved (by decide) step eq]
        exact ⟨rfl,rfl⟩

namespace Spine

/-- Check the generated argument bindings at each step. The occurrence
of a ReturnStatement is enabled by +Return on the StatementList, while
both Yield and Await are carried all the way from the function body. -/
theorem flags (d : Spine) {parts : List Node} (p : Retained c .FunctionBody (d.node parts)) :
    same d.ret.env d.fn.env := by
  have a := retained_child p (by decide) (.head _)
  have b := retained_child a (by decide) (.head _)
  have l := retained_child b (by decide) (.head _)
  have i := retained_child l (by decide) (.head _)
  have outer := inherited p (by decide) (.head _) (by decide)
  have inner := inherited a (by decide) (.head _) (by decide)
  have list := inherited b (by decide) (.head _) (by decide)
  have item := inherited l (by decide) (.head _) (by decide)
  have stmt := inherited i (by decide) (.head _) (by decide)
  exact stmt.trans (item.trans (list.trans (inner.trans outer)))

theorem returned_expression_flags (d : Spine)
    (p : Retained c .FunctionBody (d.value (.production .Expression ts ρ xs))) :
    same ρ d.fn.env := by
  have a := retained_child p (by decide) (.head _)
  have b := retained_child a (by decide) (.head _)
  have l := retained_child b (by decide) (.head _)
  have i := retained_child l (by decide) (.head _)
  have s := retained_child i (by decide) (.head _)
  exact (inherited s (by decide) (.tail _ (.head _)) (by decide)).trans (d.flags p)

theorem value_code (d : Spine)
    (p : Retained c .FunctionBody (d.value (.production .Expression ts ρ xs)))
    {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool} {e : Syntax.Expr}
    (expr : compile r opts (.production .Expression ts ρ xs) (exprPath path) cfg tail = .ok (.expr e)) :
    compile r opts (d.value (.production .Expression ts ρ xs)) path cfg tail =
      .ok (.body (.list [returned d.fn.env e])) := by
  rw [compile_value d expr]
  obtain ⟨yield,async⟩ := d.flags p
  simp only [returned,yield,async]

/-- Only AsyncGeneratorBody awaits the value of a return expression.
All three wrappers compile that expression outside tail position. -/
theorem wrapper_value_code (d : Spine) (m : k ∈ wrappers)
    (p : Retained c k (.production k us σ [d.value (.production .Expression ts ρ xs)]))
    {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool} {e : Syntax.Expr}
    (expr : compile r opts (.production .Expression ts ρ xs) (exprPath (0::path)) cfg false =
      .ok (.expr e)) :
    compile r opts (.production k us σ [d.value (.production .Expression ts ρ xs)]) path cfg tail =
      .ok (.body (.list [{
        code := if k == .AsyncGeneratorBody then .returnAwait e.code else .return e.code}])) := by
  have flags : d.fn.env .Yield = generator k ∧ d.fn.env .Await = asynchronous k :=
    wrapper_flags m p
  have visible : k ∈ FunctionBody.visible := List.mem_append_left _ (List.mem_append_right _ m)
  have h := d.value_code (retained_child p visible (.head _)) expr
  simp only [returned,flags.1,flags.2] at h
  apply compile_wrapper m
  simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact h

end Spine

end Ecma262.Runtime.ExpressionCoverage.FunctionBody
