module

public import Ecma262.Grammar.PatternEarlyAuditTargets

@[expose] public section

namespace Ecma262.Grammar.PatternEarlyAudit
open StatementErrors Supplemental
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

variable {c : Config} {x y body lhs loop : Node} {ts : Stream} {ρ : Env} {xs : List Node}
    {strict md web : Bool}

def Lexical (decl body : Node) : Prop :=
  ∃ names vars, boundNames decl = .ok names ∧ varDeclaredNames body = .ok vars ∧
    letName ∉ names ∧ names.Nodup ∧ ∀ name ∈ names, name ∉ vars

/-- Unlike a target nested in an assignment pattern, a bare loop target
uses the invalid-only test. The optional web-compatibility result survives. -/
def Targets (strict web : Bool) (loop : Node) : Prop :=
  ∀ child ∈ loop.children, child.symbol = some .LeftHandSideExpression →
    bare child = true ∨ assignmentTargetType strict web child ≠ .invalid

theorem loop_targets :
    validExpressionNode strict md web (.production .ForInOfStatement ts ρ xs) = true ↔
    Targets strict web (.production .ForInOfStatement ts ρ xs) := by
  simp only [validExpressionNode,List.all_eq_true,Targets,Node.children,Bool.or_eq_true,bne_iff_ne]
  apply forall_congr'
  intro child
  apply forall_congr'
  intro _
  by_cases h : child.symbol = some .LeftHandSideExpression
  · simp [h,raw_target h]
  · simp [h]

def Standard (cfg : Config) (web : Bool) (loop body : Node) : Prop :=
  isLabelledFunction body = false ∧
  (∀ d, direct loop .ForDeclaration = some d → Lexical d body) ∧
  Targets (cfg.strict || cfg.moduleGoal) web loop

/-- All nine standard productions. This is the local test after
supplemental grammar replacement. BoundNames are the whole binding,
including nested patterns, and the disjointness test examines only
VarDeclaredNames of the loop's Statement. -/
theorem standard_iff
    (kind : loop = .production .ForInOfStatement ts ρ xs)
    (stmt : direct loop .Statement = some body)
    (off : direct loop .Initializer = none) :
    checkIteration c web loop = .ok () ↔ Standard c web loop body := by
  subst loop
  unfold Standard
  rw [← loop_targets (md := c.moduleGoal)]
  unfold checkIteration
  simp only [stmt,off,Option.isSome_none,Bool.false_eq_true,ite_false,Node.symbol]
  cases label : isLabelledFunction body
  · cases head : direct (.production .ForInOfStatement ts ρ xs) .ForDeclaration with
    | none =>
      cases validExpressionNode (c.strict || c.moduleGoal) c.moduleGoal web
        (.production .ForInOfStatement ts ρ xs) <;> simp [pure,Except.pure]
    | some d =>
      cases n : boundNames d with
      | error => simp [Lexical,n,Bind.bind,Except.bind]
      | ok names =>
        cases b : varDeclaredNames body <;> cases v : validLexicalNames names <;>
          cases validExpressionNode (c.strict || c.moduleGoal) c.moduleGoal web
            (.production .ForInOfStatement ts ρ xs) <;>
          simp [Bind.bind,Except.bind,pure,Except.pure,Lexical,n,b,v,throw,MonadExcept.throw] <;>
          simp_all [validLexicalNames]
        split <;> intro h <;> cases h
  · simp [Bind.bind,Except.bind,throw,MonadExcept.throw]


/-- The Annex B production has a BindingIdentifier and an Initializer
as direct children. Its guard is independent of the optional call-target
extension, and the production adds no pattern-initializer alternative. -/
theorem annex_iff {head : InitializedForIn}
    (kind : loop = .production .ForInOfStatement ts ρ xs)
    (stmt : direct loop .Statement = some body)
    (on : (direct loop .Initializer).isSome = true)
    (form : initializedForIn? loop = some head) :
    checkIteration c web loop = .ok () ↔
      c.annexB = true ∧ c.strict = false ∧ c.moduleGoal = false ∧
        validIdentifier false false head.identifier = true := by
  subst loop
  unfold checkIteration
  simp only [stmt,on,ite_true,checkForInInitializer,form]
  cases c.annexB <;> cases c.strict <;> cases c.moduleGoal <;>
    cases validIdentifier false false head.identifier <;>
    simp [Bind.bind,Except.bind,pure,Except.pure,throw,MonadExcept.throw]

/-- A raw loop head requests precisely one assignment pattern on the
original left-hand side, carrying Yield and Await, without the outer In
or Return. Both synchronous forms and for-await-of use this criterion. -/
theorem in_or_of {f lp op rhs rp stmt : Node}
    (tag : lhs.symbol = some .LeftHandSideExpression)
    (s : forTarget [f,lp] [op,rhs,rp,stmt] = true) :
    request (.production .ForInOfStatement ts ρ [f,lp,lhs,op,rhs,rp,stmt]) =
      if bare lhs then some ⟨2,lhs,.AssignmentPattern,arrowArgs ρ⟩ else none := by
  simp [request,assignmentRequest,assignmentContext,tag,raw_target tag,s]

theorem await_of {f aw lp op rhs rp stmt : Node}
    (tag : lhs.symbol = some .LeftHandSideExpression)
    (s : forTarget [f,aw,lp] [op,rhs,rp,stmt] = true) :
    request (.production .ForInOfStatement ts ρ [f,aw,lp,lhs,op,rhs,rp,stmt]) =
      if bare lhs then some ⟨3,lhs,.AssignmentPattern,arrowArgs ρ⟩ else none := by
  simp [request,assignmentRequest,assignmentContext,tag,raw_target tag,s]

end Ecma262.Grammar.PatternEarlyAudit
