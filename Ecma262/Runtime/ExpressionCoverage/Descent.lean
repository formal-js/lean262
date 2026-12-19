module

public import Ecma262.Runtime.ExpressionCoverage.Binary
public import Ecma262.Runtime.ExpressionCoverage.Assignment
public import Ecma262.Runtime.ExpressionCoverage.Unary
public import Ecma262.Runtime.ExpressionCoverage.Yield
public import Ecma262.Runtime.ExpressionCoverage.Primary
public import Ecma262.Runtime.ExpressionCoverage.Calls
public import Ecma262.Runtime.ExpressionCoverage.Left
public import Ecma262.Runtime.ExpressionCoverage.Member.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A descendant, identified by following child indices in the
refined tree. A proper descendant must be strictly smaller. -/
def Within (root x : Node) := ∃ path, occurrence root path = some x

structure Below (root x : Node) : Prop where
  position : Within root x
  smaller : sizeOf x < sizeOf root

variable {root x y z : Node} {ctx : Context} {k : NT}

theorem Within.self (x : Node) : Within x x := ⟨[],rfl⟩

theorem Within.trans (a : Within x y) (b : Within y z) : Within x z := by
  obtain ⟨_,p⟩ := a
  obtain ⟨_,q⟩ := b
  exact ⟨_,occurrence_append p q⟩

theorem child (mem : y ∈ x.children) : Below x y := by
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨⟨[i],by simp [occurrence,pos]⟩,?_⟩
  have lt := List.sizeOf_lt_of_mem mem
  cases x <;> simp [Node.children] at lt ⊢ <;> omega

theorem Within.le (h : Within x y) : sizeOf y ≤ sizeOf x := by
  obtain ⟨path,pos⟩ := h
  induction path generalizing x with
  | nil => cases pos;exact Nat.le_refl _
  | cons i path ih =>
    cases entry : x.children[i]? <;> simp [occurrence,entry] at pos
    exact Nat.le_trans (ih pos) (Nat.le_of_lt (child (List.mem_of_getElem? entry)).smaller)

theorem Within.below (h : Within x y) (b : Below y z) : Below x z :=
  ⟨h.trans b.position,Nat.lt_of_lt_of_le b.smaller h.le⟩

theorem Within.child (h : Within x y) (m : z ∈ y.children) : Below x z :=
  h.below (ExpressionCoverage.child m)

theorem Within.contains (h : Within root x) (tag : x.symbol = some k) :
    root.contains k = true := by
  obtain ⟨path,p⟩ := h
  induction path generalizing root with
  | nil =>
    cases p
    cases x <;> unfold Node.contains <;> rw [Node.fold] <;> simp [tag]
  | cons i path ih =>
    cases entry : root.children[i]? <;> simp [occurrence,entry] at p
    have sub := ih p
    have mem := List.mem_of_getElem? entry
    cases root <;> simp only [Node.children] at mem
    · contradiction
    all_goals
      unfold Node.contains
      rw [Node.fold,Supplemental.fold_children]
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem mem,sub⟩))

def pending : List NT :=
  [.ArrowFunction,.AsyncArrowFunction,.FunctionExpression,.ClassExpression,.GeneratorExpression,
   .AsyncFunctionExpression,.AsyncGeneratorExpression,.ArrayLiteral,.ObjectLiteral]

def operators := SyntaxCoverage.binaryLevels ++ Unary.levels ++ [.AssignmentExpression,.YieldExpression]
def references := Left.kinds ++ Calls.kinds ++ Member.kinds ++ Primary.kinds ++ [.IdentifierReference,.Literal]
def categories := operators ++ references ++ pending

/-- Translations needed at a child. A tagged template supplies a site
and substitutions, whereas an untagged template evaluates as an expression.
Arguments and assignment patterns have separate compiler result types. -/
structure Solved (ctx : Context) (x : Node) : Prop where
  expression : ∀ k ∈ categories, Input ctx k x → Binary.Output ctx k x
  pattern : Input ctx .AssignmentPattern x → Assignment.Pattern ctx x
  arguments : Input ctx .Arguments x → ArgsReady ctx x
  tagged : ∀ ts ρ xs, x = .production .TemplateLiteral ts ρ xs →
    ρ .Tagged = true → Input ctx .TemplateLiteral x → TemplateReady ctx x
  untagged : ∀ ts ρ xs, x = .production .TemplateLiteral ts ρ xs →
    ρ .Tagged = false → Input ctx .TemplateLiteral x → Typed ctx x

def Smaller (ctx : Context) (x : Node) := ∀ y, Below x y → Solved ctx y

theorem Typed.output (typed : Typed ctx x) : Binary.Output ctx k x := by
  intro path tail
  obtain ⟨e,good,info⟩ := typed path tail
  exact ⟨e,good,fun _ => info⟩

theorem Solved.typed (h : Solved ctx x) (m : k ∈ categories) (ordinary : k ≠ .CoalesceExpressionHead)
    (p : Input ctx k x) : Typed ctx x := (h.expression _ m p).typed ordinary

end Ecma262.Runtime.ExpressionCoverage
