module

public import Ecma262.Runtime.ExpressionCoverage.Member.Common

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Templates
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def levels := [NT.TemplateLiteral,.SubstitutionTemplate,.TemplateSpans,.TemplateMiddleList]

/-- The descent stops at the first embedded Expression. In particular a template
inside a substitution has its own, separate list of substitutions. -/
inductive Substitution : Node → Node → Prop
  | direct {k : NT} {x : Node} {xs : List Node} (level : k ∈ levels) (mem : x ∈ xs) (tag : x.symbol = some .Expression) :
      Substitution (.production k ts ρ xs) x
  | nested {k : NT} {x y : Node} {xs : List Node} (level : k ∈ levels) (mem : y ∈ xs) (sub : Substitution y x) :
      Substitution (.production k ts ρ xs) x

variable {ctx : Context} {k j nt : NT} {x y n : Node} {xs : List Node}
    {ts : Stream} {ρ : Env}

theorem smaller_of_mem (m : y ∈ xs) : sizeOf y < sizeOf (Node.production k ts ρ xs) := by
  have := List.sizeOf_lt_of_mem m
  simp only [Node.production.sizeOf_spec]
  omega

theorem Substitution.smaller (h : Substitution n x) : sizeOf x < sizeOf n := by
  induction h with
  | direct _ m _ => exact smaller_of_mem m
  | nested _ m _ ih => exact Nat.lt_trans ih (smaller_of_mem m)

theorem contains_of_mem (m : y ∈ xs) (hit : y.contains nt = true) :
    (Node.production k ts ρ xs).contains nt = true := by
  rw [Node.contains,Node.fold,Supplemental.fold_children]
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨_,List.mem_map_of_mem m,hit⟩))

theorem Substitution.contains (h : Substitution n x) (hit : x.contains nt = true) :
    n.contains nt = true := by
  induction h with
  | direct _ m _ => exact contains_of_mem m hit
  | nested _ m _ ih => exact contains_of_mem m (ih hit)

theorem Substitution.descendant (h : Substitution n x) :
    ∃ path, AnnexC.occurrence n path = some x := by
  induction h with
  | direct _ m _ =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
    exact ⟨[i],by simp [AnnexC.occurrence,Node.children,hi]⟩
  | nested _ m _ ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨path,occ⟩ := ih
    exact ⟨i::path,by simp [AnnexC.occurrence,Node.children,hi,occ]⟩

def Children (ctx : Context) (n : Node) :=
  ∀ x, Substitution n x → Input ctx .Expression x → Typed ctx x

theorem Children.child (h : Children ctx (.production k ts ρ xs))
    (level : k ∈ levels) (mem : y ∈ xs) : Children ctx y :=
  fun _ sub => h _ (.nested level mem sub)

theorem child (p : Input ctx k (.production k ts ρ xs)) (level : k ∈ levels)
    (mem : x ∈ xs) (gen : Retained ctx.grammar j x) : Input ctx j x := by
  refine ⟨gen,p.valid.child mem ?_⟩
  intro rest
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
  rcases level with rfl|rfl|rfl|rfl <;> cases x <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl

theorem row (p : Input ctx k (.production k ts ρ xs)) (level : k ∈ levels) :
    ∃ r ∈ rows ctx.grammar k, Row ctx.grammar r xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = y at h
  cases h with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
      rcases level with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨r,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨r,mem,StatementAudit.Bindings.project f (StatementAudit.unchanged _) _⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨r,mem,StatementAudit.Bindings.project f below _⟩
    | assignment _ _ context =>
      simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
      rcases level with rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem checked (p : Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs)) :
    validTemplate (.production .TemplateLiteral ts ρ xs) = true := by
  have check := p.valid.here.2
  cases h : validTemplate (.production .TemplateLiteral ts ρ xs)
  · simp only [ExpressionErrors.checkPrimary,h] at check
    contradiction
  · rfl

theorem bounds (p : Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs)) :
    let tokens := templateTokens (.production .TemplateLiteral ts ρ xs)
    tokens.length < 2^32 ∧ (ρ .Tagged = false → ∀ t ∈ tokens, t.contains .NotEscapeSequence = false) := by
  have h := checked p
  simp [validTemplate] at h
  exact ⟨h.1,fun no => h.2.resolve_left (by simp [no])⟩

/-- These seven alternatives retain the actual checked substitutions
without imposing any representation bound on cooked or raw strings. -/
inductive Tree (ctx : Context) : NT → Node → Prop
  | one (ok : validTemplate (.production .TemplateLiteral ws η [.token .NoSubstitutionTemplate t a]) = true) :
      Tree ctx .TemplateLiteral (.production .TemplateLiteral ws η [.token .NoSubstitutionTemplate t a])
  | wrapped (ok : validTemplate (.production .TemplateLiteral ws η [part]) = true)
      (sub : Tree ctx .SubstitutionTemplate part) :
      Tree ctx .TemplateLiteral (.production .TemplateLiteral ws η [part])
  | head (typed : Typed ctx (.production .Expression us σ ys)) (rest : Tree ctx .TemplateSpans spans) :
      Tree ctx .SubstitutionTemplate (.production .SubstitutionTemplate ws η
        [.token .TemplateHead t a,.production .Expression us σ ys,spans])
  | last : Tree ctx .TemplateSpans (.production .TemplateSpans ws η [.token .TemplateTail t a])
  | spans (m : Tree ctx .TemplateMiddleList part) :
      Tree ctx .TemplateSpans (.production .TemplateSpans ws η [part,.token .TemplateTail t a])
  | middle (typed : Typed ctx (.production .Expression us σ ys)) :
      Tree ctx .TemplateMiddleList (.production .TemplateMiddleList ws η
        [.token .TemplateMiddle t a,.production .Expression us σ ys])
  | more (m : Tree ctx .TemplateMiddleList part) (typed : Typed ctx (.production .Expression us σ ys)) :
      Tree ctx .TemplateMiddleList (.production .TemplateMiddleList ws η
        [part,.token .TemplateMiddle t a,.production .Expression us σ ys])

theorem deriveTree {ctx : Context} {k : NT} {n : Node} (p : Input ctx k n) (level : k ∈ levels) (ready : Children ctx n) :
    Tree ctx k n := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  obtain ⟨r,mem,fit⟩ := row p level
  have descend {x : Node} {j : NT} := child (j := j) (x := x) p level
  have down {y : Node} := ready.child (y := y) level
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
  rcases level with rfl|rfl|rfl|rfl
  · change r ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases fit with | token final => cases final; exact .one (checked p)
    · cases fit with | call sub final =>
        cases final
        exact .wrapped (checked p) (deriveTree (descend (by simp) sub) (by decide) (down (by simp)))
  · change r ∈ [_] at mem
    cases List.mem_singleton.mp mem
    cases fit with | token rest =>
      cases rest with | call e next =>
        cases next with | call sub final =>
          cases final
          exact .head (ready _ (.direct (by decide) (by simp) rfl) (descend (by simp) e))
            (deriveTree (descend (by simp) sub) (by decide) (down (by simp)))
  · change r ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases fit with | token final => cases final; exact .last
    · cases fit with | call sub rest =>
        cases rest with | token final =>
          cases final
          exact .spans (deriveTree (descend (by simp) sub) (by decide) (down (by simp)))
  · change r ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases fit with | token rest =>
        cases rest with | call e final =>
          cases final
          exact .middle (ready _ (.direct (by decide) (by simp) rfl) (descend (by simp) e))
    · cases fit with | call sub rest =>
        cases rest with | token next =>
          cases next with | call e final =>
            cases final
            exact .more (deriveTree (descend (by simp) sub) (by decide) (down (by simp)))
              (ready _ (.direct (by decide) (by simp) rfl) (descend (by simp) e))
termination_by sizeOf n
decreasing_by all_goals subst_vars; simp_all only [Node.production.injEq, and_true, true_and]; subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.Templates
