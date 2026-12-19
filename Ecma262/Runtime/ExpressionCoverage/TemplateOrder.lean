module

public import Ecma262.Runtime.ExpressionCoverage.TemplateGrammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Templates
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {ctx : Context} {k : NT} {x y n : Node} {xs : List Node}
    {ts : Stream} {ρ : Env} {t : Token} {path : List Nat}
    {ev : IR.Exp} {subs : List IR.Exp} {i : Nat}

theorem components (level : k ∈ levels) :
    templateChildren (.production k ts ρ xs) = xs.flatMap templateChildren := by
  unfold templateChildren
  rw [Node.fold,Supplemental.fold_children,List.flatMap_def]
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
  rcases level with rfl|rfl|rfl|rfl <;> rfl

theorem expressions (level : k ∈ levels) :
    templateExpressions (.production k ts ρ xs) = xs.flatMap templateExpressions := by
  unfold templateExpressions
  rw [components level,List.filter_flatMap]

theorem tokens (level : k ∈ levels) :
    templateTokens (.production k ts ρ xs) = xs.flatMap templateTokens := by
  unfold templateTokens
  rw [components level,List.filter_flatMap]

def tokenKinds := [NT.NoSubstitutionTemplate,.TemplateHead,.TemplateMiddle,.TemplateTail]

theorem expression_leaf :
    templateExpressions (.production .Expression ts ρ xs) = [.production .Expression ts ρ xs] := rfl

theorem expression_bare :
    templateTokens (.production .Expression ts ρ xs) = [] := rfl

theorem token_leaf (kind : k ∈ tokenKinds) : templateTokens (.token k t xs) = [.token k t xs] := by
  simp only [tokenKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl <;> rfl

theorem token_bare (kind : k ∈ tokenKinds) : templateExpressions (.token k t xs) = [] := by
  simp only [tokenKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl <;> rfl

/-- Every complete literal contributes one more token than substitution,
whether or not any substitution itself contains further templates. -/
theorem Tree.width (h : Tree ctx k n) :
    (templateTokens n).length = (templateExpressions n).length +
      (if k = .TemplateMiddleList then 0 else 1) := by
  induction h <;>
    simp (disch := decide) only [expressions,tokens,expression_leaf,expression_bare,token_leaf,
      token_bare,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,List.length_append,
      List.length_cons,List.length_nil,reduceCtorEq,ite_false,ite_true] at * <;> omega

/-- Each evaluation comes from the corresponding embedded Expression,
with the path indices prepended in the order used by compileNode. -/
def Source (ctx : Context) (n : Node) (path : List Nat) (x : Node) (ev : IR.Exp) : Prop :=
  ∃ rel e, AnnexC.occurrence n rel = some x ∧
    compile ctx.realm ctx.opts x (rel.reverse ++ path) ctx.cfg false = .ok (.expr e) ∧
    Metadata ctx x e ∧ ev = e.code

theorem Source.direct (child : n.children[i]? = some x)
    (done : compile ctx.realm ctx.opts x (i::path) ctx.cfg false = .ok (.expr e))
    (md : Metadata ctx x e) : Source ctx n path x e.code :=
  ⟨[i],e,by simp [AnnexC.occurrence,child],done,md,rfl⟩

theorem Source.lift (child : n.children[i]? = some y)
    (src : Source ctx y (i::path) x ev) : Source ctx n path x ev := by
  obtain ⟨rel,e,occ,done,md,rfl⟩ := src
  refine ⟨i::rel,e,by simp [AnnexC.occurrence,child,occ],?_,md,rfl⟩
  simpa using done

inductive Aligned (ctx : Context) (n : Node) (path : List Nat) :
    List Node → List IR.Exp → Prop
  | nil : Aligned ctx n path [] []
  | cons {item eval ns es} (src : Source ctx n path item eval) (rest : Aligned ctx n path ns es) :
      Aligned ctx n path (item::ns) (eval::es)

theorem Aligned.length (h : Aligned ctx n path xs subs) : xs.length = subs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Aligned.lift (h : Aligned ctx y (i::path) xs subs) (child : n.children[i]? = some y) :
    Aligned ctx n path xs subs := by
  generalize eq : i :: path = route at h
  induction h with
  | nil => exact .nil
  | cons src _ ih =>
    cases eq
    exact .cons (src.lift child) ih

theorem Aligned.snoc (h : Aligned ctx n path xs subs) (last : Source ctx n path x ev) :
    Aligned ctx n path (xs ++ [x]) (subs ++ [ev]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons src _ ih => exact .cons src ih

end Ecma262.Runtime.ExpressionCoverage.Templates
