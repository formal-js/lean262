module

public import Ecma262.Runtime.ExpressionCoverage.Descent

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
  {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}

def kinds := [NT.FunctionBody,.GeneratorBody,.AsyncFunctionBody,.AsyncGeneratorBody]
def layers := [NT.FunctionBody,.FunctionStatementList,.StatementList,
  .StatementListItem,.Statement,.ReturnStatement]
def wrappers := [NT.GeneratorBody,.AsyncFunctionBody,.AsyncGeneratorBody]

def definitions := [NT.FunctionDeclaration,.FunctionExpression,.AsyncFunctionDeclaration,
  .AsyncFunctionExpression,.GeneratorDeclaration,.GeneratorExpression,.AsyncGeneratorDeclaration,
  .AsyncGeneratorExpression,.ConciseBody,.AsyncConciseBody]

def visible := ([NT.ExpressionStatement,.ThrowStatement] ++ layers) ++ wrappers ++ definitions

private theorem visible_row (p : Retained c k (.production k ts ρ xs)) (m : k ∈ visible) :
    ∃ row ∈ rows c k, Row c row xs := by
  generalize eq : Node.production k ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    simp only [visible,layers,wrappers,definitions,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at m
    have syn : LexicalAudit.syntactic k := by
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨_,mem,fit⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project fit (StatementAudit.unchanged _) mask⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project fit below mask⟩
    | assignment _ _ context =>
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Supplemental.assignmentContext] at context
    | _ => contradiction

private theorem on_row (row : Row c atoms xs) (mem : .production j us σ ys ∈ xs) :
    Retained c j (.production j us σ ys) := by
  induction row with
  | nil => contradiction
  | word _ _ ih | token _ ih => cases mem with | tail _ m => exact ih m
  | call gen _ ih =>
    cases mem with
    | head => exact gen
    | tail _ m => exact ih m

theorem retained_child (p : Retained c k (.production k ts ρ xs)) (m : k ∈ visible)
    (mem : .production j us σ ys ∈ xs) : Retained c j (.production j us σ ys) := by
  obtain ⟨_,_,row⟩ := visible_row p m
  exact on_row row mem

theorem sub (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ ([NT.ExpressionStatement,.ThrowStatement] ++ layers) ++ wrappers)
    (mem : .production j us σ ys ∈ xs) : Input ctx j (.production j us σ ys) := by
  refine ⟨retained_child p.generated (List.mem_append_left _ m) mem,p.valid.child mem ?_⟩
  intro rest
  simp only [layers,wrappers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl

/-- Source spans and inherited grammar parameters at each level of
the single-statement function body. -/
structure Header where
  span : Grammar.Stream
  env : Env

def Header.node (h : Header) (k : NT) (xs : List Node) := Node.production k h.span h.env xs

structure Spine where
  fn : Header
  statements : Header
  list : Header
  item : Header
  statement : Header
  ret : Header
  keyword : Grammar.Stream
  semi : Grammar.Stream

namespace Spine

def node (d : Spine) (args : List Node) :=
  d.fn.node .FunctionBody [d.statements.node .FunctionStatementList [
    d.list.node .StatementList [d.item.node .StatementListItem [
      d.statement.node .Statement [d.ret.node .ReturnStatement args]]]]]

def bare (d : Spine) := d.node [.terminal d.keyword,.terminal d.semi]
def value (d : Spine) (e : Node) := d.node [.terminal d.keyword,e,.terminal d.semi]

theorem expression (d : Spine) (p : Input ctx .FunctionBody (d.value (.production .Expression ts ρ xs))) :
    Input ctx .Expression (.production .Expression ts ρ xs) := by
  have a := sub p (by decide) (.head _)
  have b := sub a (by decide) (.head _)
  have l := sub b (by decide) (.head _)
  have i := sub l (by decide) (.head _)
  have s := sub i (by decide) (.head _)
  exact sub s (by decide) (.tail _ (.head _))

theorem below (d : Spine) (x : Node) : Below (d.value x) x := by
  refine ⟨⟨[0,0,0,0,0,1],rfl⟩,?_⟩
  simp [value,node,Header.node]
  omega

end Spine

end Ecma262.Runtime.ExpressionCoverage.FunctionBody
