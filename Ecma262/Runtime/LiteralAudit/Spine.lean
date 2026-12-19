module

public import Ecma262.Runtime.LiteralAudit.Token

@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar ScriptSyntax JSONScript
open SourceTranslation (layers)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A single primitive token under the one-child expression productions,
from Literal through PrimaryExpression and the precedence levels. -/
inductive Spine (nt : NT) (t : Token) (x : Node) : Node → Prop
  | atom : Spine nt t x (.token nt t [x])
  | layer (kind : k ∈ layers) (child : Spine nt t x n) :
      Spine nt t x (.production k ts ρ [n])

variable {nt : NT} {t : Token} {x n : Node} {opts : Options} {cfg c : Config}
    {ts : Grammar.Stream} {ρ : Env}

theorem Literal.spine (form : Literal c n) :
    ∃ nt ∈ kinds, ∃ (t : Token) (p : Parse c nt [] (input t.text)), Spine nt t (root p) n := by
  cases form with
  | token k p => exact ⟨_,k,_,p,.layer (by decide) .atom⟩

theorem primary_spine (p : Parse c .PrimaryExpression args ts)
    (form : primaryLiteral (root p)) :
    ∃ nt ∈ kinds, ∃ (t : Token) (d : Parse c nt [] (input t.text)), Spine nt t (root d) (root p) := by
  obtain ⟨_,_,_,eq,ok⟩ := primary_parse p form
  obtain ⟨_,m,_,d,child⟩ := ok.spine
  rw [eq]
  exact ⟨_,m,_,d,.layer (by decide) child⟩

theorem token_rule (c : Config) (member : nt ∈ kinds) :
    (⟨[],[.token nt []],.always⟩ : Rule) ∈ productions c .Literal := by
  simp [kinds] at member
  change _ ∈ rulesLiteral
  rcases member with rfl|rfl|rfl|rfl <;> simp [rulesLiteral]

def expression (member : nt ∈ kinds) (t : Token) (p : Parse c nt [] (input t.text))
    (args : List Argument) : Parse c .Expression args [t] :=
  (Build.token t (token_rule c member) p).literal.assignment.expression.parse args

theorem expression_spine (member : nt ∈ kinds) (t : Token)
    (p : Parse c nt [] (input t.text)) (args : List Argument) :
    Spine nt t (root p) (root (expression member t p args)) := by
  unfold expression
  rw [Build.root_parse]
  iterate 22 apply Spine.layer (by decide)
  simp only [Build.lexical_forest]
  exact .atom

theorem Spine.uncovered (m : nt ∈ kinds) (s : Spine nt t x n) :
    n.symbol ≠ some .CoverParenthesizedExpressionAndArrowParameterList ∧
    n.symbol ≠ some .CoverCallExpressionAndAsyncArrowHead ∧
    n.symbol ≠ some .CoverAwaitExpressionAndAwaitUsingDeclarationHead := by
  cases s with
  | atom =>
    simp [kinds] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp [Node.symbol]
  | layer k =>
    simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at k
    repeat' first | cases k | (simp [Node.symbol];done) | (rename_i m; cases m)

theorem Spine.ready (m : nt ∈ kinds) (s : Spine nt t x n) (ok : fullyRefined x) :
    normalizeEquivalentCovers n = n ∧ fullyRefined n = true := by
  induction s with
  | atom =>
    exact ⟨rfl,(Supplemental.complete_iff _).mpr
      ⟨rfl,by simpa [Node.children] using ok⟩⟩
  | @layer k child ts env kind inner ih =>
    obtain ⟨left,mid,right⟩ := inner.uncovered m
    suffices ready : fullyRefined (.production k ts env [child]) = true from
      ⟨Supplemental.normalize_complete ready,ready⟩
    refine (Supplemental.complete_iff _).mpr ⟨?_,by simpa [Node.children] using ih.2⟩
    simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
    repeat' first | rfl | rcases kind with rfl|kind
    all_goals simp [Supplemental.request,left,right,Supplemental.assignmentRequest,Supplemental.assignmentContext]

end Ecma262.Runtime.LiteralAudit
