module

public import Ecma262.Runtime.ExpressionCoverage.Classes
public import Ecma262.Runtime.ExpressionCoverage.Patterns
public import Ecma262.Runtime.ExpressionCoverage.Objects
public import Ecma262.Runtime.ExpressionCoverage.Arrays
public import Ecma262.Runtime.ExpressionCoverage.Induction
public import Ecma262.Runtime.ExpressionCoverage.Template

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x y root : Node} {k : NT}

theorem Smaller.substitutions (ih : Smaller ctx x) : Templates.Children ctx x :=
  fun y op => (ih y ⟨op.descendant,op.smaller⟩).get (by decide)

/-- Open cases at a single production. Each induction hypothesis
is available only for a strict descendant in the refined tree. -/
structure Remaining (ctx : Context) (x : Node) : Prop where
  literal : ∀ k ∈ pending, Input ctx k x → Typed ctx x
  pattern : Input ctx .AssignmentPattern x → Assignment.Pattern ctx x

theorem step (ih : Smaller ctx x) (rest : Remaining ctx x) : Solved ctx x where
  expression _ m p := ih.core m p (fun h => rest.literal _ h p)
  pattern := rest.pattern
  arguments := ih.arguments
  tagged _ _ _ eq tag p := by
    subst x
    exact Templates.tagged p tag ih.substitutions
  untagged _ _ _ eq tag p := by
    subst x
    exact Templates.untagged p tag ih.substitutions

def Support (ctx : Context) (root : Node) :=
  ∀ x, Within root x → Smaller ctx x → Remaining ctx x

theorem solved (ok : Support ctx root) : Solved ctx root :=
  close root fun x loc ih => step ih (ok x loc ih)

def functions : List NT :=
  [.ArrowFunction,.AsyncArrowFunction,.FunctionExpression,.GeneratorExpression,
   .AsyncFunctionExpression,.AsyncGeneratorExpression]

def remainingKinds := Classes.memberKinds ++ functions

theorem Within.excludes (loc : Within root x) (h : root.contains k = false) :
    x.contains k = false := by
  obtain ⟨path,p⟩ := loc
  induction path generalizing root with
  | nil => cases p;exact h
  | cons i path ih =>
    cases entry : root.children[i]? <;> simp [AnnexC.occurrence,entry] at p
    refine ih ?_ p
    have mem := List.mem_of_getElem? entry
    have eq : root.contains k = (root.symbol == some k || root.children.any (Node.contains k)) := by
      cases root <;> simp [Node.contains,Node.fold,Node.children,Supplemental.fold_children]
    rw [eq] at h
    exact (Bool.not_eq_true _).mp (List.any_eq_false.mp (Bool.or_eq_false_iff.mp h).2 _ mem)

theorem Smaller.arrays (ih : Smaller ctx x) : Arrays.Ready ctx x :=
  fun y op => (ih y ⟨op.descendant,op.smaller⟩).get (by decide)

/-- A test on grammar symbols, independent of the compiler, source
size and evaluation. It permits arbitrary nesting of the supported
operators, calls, optional chains, argument lists and templates. -/
def core (root : Node) := !remainingKinds.any root.contains

theorem core_iff :
    core root = true ↔ ∀ k ∈ remainingKinds, root.contains k = false := by
  simp [core,List.any_eq_false]

theorem core_down (clean : core root = true) (loc : Within root x) : core x = true :=
  core_iff.mpr fun k mem => loc.excludes (core_iff.mp clean k mem)

theorem Input.tag (p : Input ctx k x) : x.symbol = some k := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  rfl

/-- Class heritage is evaluated in strict mode even when the containing
script is sloppy. Its translation has a separate proof obligation. -/
theorem components (ih : Smaller ctx x)
    (obj : Input ctx .ObjectLiteral x → Typed ctx x)
    (cls : Input ctx .ClassExpression x → Typed ctx x)
    (fn : ∀ k ∈ functions, Input ctx k x → Typed ctx x) : Remaining ctx x := by
  refine ⟨?_,fun p => Patterns.pattern p ih⟩
  intro k m p
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact fn _ (by decide) p | skip
  · exact cls p
  · exact Arrays.typed p ih.arrays
  · exact obj p

theorem Smaller.object (ih : Smaller ctx x) (noMethods : x.contains .MethodDefinition = false)
    (p : Input ctx .ObjectLiteral x) : Typed ctx x :=
  Objects.typed p (Objects.ready_without_methods noMethods (fun z b => (ih z b).get (by decide)))

theorem core_solved {x : Node} (clean : core x = true) (ctx : Context) : Solved ctx x := by
  have sub (c : Context) : Smaller c x :=
    fun y pos => core_solved (core_down clean pos.position) c
  have forbid := core_iff.mp clean
  have absent : Classes.NoMembers x := fun k m => forbid k (List.mem_append_left _ m)
  refine step (sub ctx) (components (sub ctx) ((sub ctx).object (absent _ (by decide)))
    (fun p => Classes.derived p (sub _) absent) ?_)
  intro k m p
  exact (Bool.false_ne_true ((forbid k (List.mem_append_right _ m)).symm.trans
    ((Within.self x).contains p.tag))).elim
termination_by sizeOf x
decreasing_by exact pos.smaller

theorem core_typed (clean : core root = true) (loc : Within root x) (m : k ∈ categories)
    (ordinary : k ≠ .CoalesceExpressionHead) (p : Input ctx k x) : Typed ctx x :=
  (core_solved (core_down clean loc) ctx).typed m ordinary p

theorem expression (p : Input ctx .Expression x) (h : core x = true) : Typed ctx x :=
  core_typed h (.self _) (by decide) (by decide) p

end Ecma262.Runtime.ExpressionCoverage
