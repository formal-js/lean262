module

public import Ecma262.Runtime.ExpressionCoverage.Patterns.Rules
public import Ecma262.Runtime.ExpressionCoverage.Atoms.Identifier
public import Ecma262.Runtime.ExpressionCoverage.Arrays.Grammar
public import Ecma262.Runtime.ExpressionCoverage.ObjectsProperty

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Patterns
open Grammar ScriptSyntax

set_option maxRecDepth 12288
set_option maxHeartbeats 2200000

variable {ctx : Context} {x : Node} {ts us : Grammar.Stream}
    {ρ σ : Env} {xs ys : List Node} {path : List Nat}

theorem initializer (p : Input ctx .Initializer x) (ih : Ready ctx x)
    (path : List Nat) : ∃ e, Gives ctx path x (.expr e) := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide) (by decide)
  change row ∈ [_] at m
  cases List.mem_singleton.mp m
  cases h with
  | word _ tail =>
    cases tail with
    | call rhs tail =>
      cases tail
      obtain ⟨e,code,_⟩ := ih _ (child (.tail _ (.head _))) _ (by decide)
        (sub p (by decide) (.tail _ (.head _)) rhs) (1::path) false
      exact ⟨e,DeclarationAudit.compile_initializer code⟩

theorem shorthand (p : Input ctx .AssignmentProperty
    (.production .AssignmentProperty ts ρ (.production .IdentifierReference us σ xs :: ys)))
    (id : Input ctx .IdentifierReference (.production .IdentifierReference us σ xs))
    (path : List Nat) :
    ∃ e, Gives ctx path (.production .IdentifierReference us σ xs) (.expr e) ∧
      ∀ init, ∃ ps, Destructuring.assignmentShorthand e init = .ok (.properties ps) := by
  obtain ⟨ps,read,code⟩ := Atoms.identifier_program id
  refine ⟨_,code path false,?_⟩
  have simple : assignmentTargetType ctx.cfg.strict ctx.web
      (.production .IdentifierReference us σ xs) = .simple :=
    eq_of_beq (valid p.valid (by decide))
  have accepted := (Atoms.identifier_metadata id.generated read).target
  rw [simple] at accepted
  change _ = Syntax.Target.simple at accepted
  intro init
  unfold Destructuring.assignmentShorthand
  rw [accepted]
  -- Both representable identifiers and oversized identifiers have a
  -- compiled property. The latter retains the required-value failure.
  unfold Syntax.identifierExpr
  split <;> exact ⟨_,rfl⟩

theorem property (p : Input ctx .AssignmentProperty x) (ih : Ready ctx x) (more : Next ctx x)
    (path : List Nat) : Result ctx .AssignmentProperty x path := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide) (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h with
    | call id tail =>
      cases tail
      obtain ⟨e,code,emit⟩ := shorthand p (sub p (by decide) (.head _) id) (0::path)
      obtain ⟨ps,ok⟩ := emit none
      exact ⟨.properties ps,built p.valid (by decide) [.part (.expression e)]
        (.cons code .nil) ok,.property⟩
  · cases h with
    | call id tail =>
      cases tail with
      | call init tail =>
        cases tail
        obtain ⟨e,code,emit⟩ := shorthand p (sub p (by decide) (.head _) id) (0::path)
        obtain ⟨v,rhs⟩ := initializer (sub p (by decide) (.tail _ (.head _)) init)
          (descend ih (.tail _ (.head _))) (1::path)
        obtain ⟨ps,ok⟩ := emit (some v.code)
        exact ⟨.properties ps,built p.valid (by decide) [.part (.expression e),.part (.expression v)]
          (.cons code (.cons rhs .nil)) ok,.property⟩
  · cases h with
    | call name tail =>
      cases tail with
      | word colon tail =>
        cases tail with
        | call rhs tail =>
          cases tail
          obtain ⟨key,code,_⟩ := Objects.propertyOfExpr (sub p (by decide) (.head _) name)
            (child (.head _)).position (fun y pos => ih y pos _ (by decide)) (0::path)
          have recInput := sub p (by decide) (.tail _ (.tail _ (.head _))) rhs
          obtain ⟨v,h,shape⟩ := more _ (.tail _ (.tail _ (.head _))) _ (by decide) recInput (2::path)
          cases shape with
          | @element e =>
            exact ⟨.properties [.mk key e],built p.valid (by decide)
              [.part (.literal (.propertyName key)),.part (.word [58]),.element e]
              (.cons code (.word colon (.cons h .nil))) rfl,.property⟩

end Ecma262.Runtime.ExpressionCoverage.Patterns
