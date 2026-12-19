module

public import Ecma262.Runtime.ExpressionCoverage.Left
public import Ecma262.Runtime.ExpressionCoverage.Member.Grammar
public import Ecma262.Runtime.ExpressionCoverage.Primary.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReferenceShape
open Grammar ScriptSyntax ExpressionCoverage LoopAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {x y : Node} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

/-- §8.3 IsIdentifierRef follows exactly these single-child productions
from an assignment target. The spans and inherited parameters on each
of them are retained independently. -/
inductive Direct (ctx : Context) : Node → Node → Prop where
  | primary {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
      (checked : Input ctx .IdentifierReference (.production .IdentifierReference us σ xs)) :
      Direct ctx (.production .PrimaryExpression ts ρ [.production .IdentifierReference us σ xs])
        (.production .IdentifierReference us σ xs)
  | member {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
      (child : Direct ctx (.production .PrimaryExpression us σ xs) ident) :
      Direct ctx (.production .MemberExpression ts ρ [.production .PrimaryExpression us σ xs]) ident
  | newer {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
      (child : Direct ctx (.production .MemberExpression us σ xs) ident) :
      Direct ctx (.production .NewExpression ts ρ [.production .MemberExpression us σ xs]) ident
  | lhs {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
      (child : Direct ctx (.production .NewExpression us σ xs) ident) :
      Direct ctx (.production .LeftHandSideExpression ts ρ [.production .NewExpression us σ xs]) ident

theorem Direct.shape (path : Direct ctx x y) (strict web : Bool) :
    ExpressionErrors.shape strict web x =
      {target := ExpressionErrors.identifierTarget strict y, identifierRef := true,
        restrictedDelete := true} := by
  induction path with
  | primary => rfl
  | member _ ih | newer _ ih | lhs _ ih => exact ih

private theorem primary (p : Input ctx .PrimaryExpression x) (hit : isIdentifierRef x) :
    ∃ y, Direct ctx x y := by
  obtain ⟨ts,ρ,xs,rfl,hd⟩ := Primary.head p
  cases hd with
  | thisWord | regexp => contradiction
  | operand kind sub =>
    simp only [Primary.direct,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,.primary (Primary.input_child p (by decide) (.head _) sub)⟩
    all_goals try contradiction
    obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := Primary.group
      (Primary.input_child p (by decide) (.head _) sub)
    cases eq
    contradiction

private theorem member (p : Input ctx .MemberExpression x) (hit : isIdentifierRef x) :
    ∃ y, Direct ctx x y := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h,_⟩ := Member.grammar p (by decide)
  change row ∈ [_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases h with | call sub last =>
      cases last
      obtain ⟨_,d⟩ := primary ⟨sub,Member.valid_child p.valid (by decide) (.head _)⟩ hit
      exact ⟨_,.member d⟩
  all_goals
    repeat' first | contradiction | (cases ‹StatementAudit.Bindings.Row _ _ _›)

private theorem newer (p : Input ctx .NewExpression x) (hit : isIdentifierRef x) :
    ∃ y, Direct ctx x y := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := Left.grammar p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call sub last =>
      cases last
      obtain ⟨_,d⟩ := member (Left.inputChild p (by decide) (.head _) sub) hit
      exact ⟨_,.newer d⟩
  · cases h with | word _ tail =>
      cases tail with | call _ last =>
        cases last
        contradiction

theorem call (ts : Grammar.Stream) (ρ : Env) (xs : List Node) :
    isIdentifierRef (.production .CallExpression ts ρ xs) = false := by
  unfold isIdentifierRef ExpressionErrors.shape
  rw [Node.fold]
  split <;> first | rfl | (cases ‹Node.production _ _ _ _ = Node.production _ _ _ _› <;> rfl)

theorem optional (ts : Grammar.Stream) (ρ : Env) (xs : List Node) :
    isIdentifierRef (.production .OptionalExpression ts ρ xs) = false := by
  unfold isIdentifierRef ExpressionErrors.shape
  rw [Node.fold]
  split <;> first | rfl | (cases ‹Node.production _ _ _ _ = Node.production _ _ _ _› <;> rfl)

theorem direct_iff (p : Input ctx .LeftHandSideExpression x) :
    isIdentifierRef x ↔ ∃ y, Direct ctx x y := by
  constructor
  · intro hit
    obtain ⟨_,_,_,rfl⟩ := p.shape
    obtain ⟨row,m,h⟩ := Left.grammar p (by decide)
    change row ∈ [_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · cases h with | call sub last =>
        cases last
        obtain ⟨_,d⟩ := newer (Left.inputChild p (by decide) (.head _) sub) hit
        exact ⟨_,.lhs d⟩
    · cases h with | call _ last =>
        cases last
        exact False.elim (Bool.noConfusion (hit.symm.trans (call _ _ _)))
    · cases h with | call _ last =>
        cases last
        exact False.elim (Bool.noConfusion (hit.symm.trans (optional _ _ _)))
  · rintro ⟨_,d⟩
    unfold isIdentifierRef
    rw [d.shape]

theorem Direct.checked (d : Direct ctx x y) : Input ctx .IdentifierReference y := by
  induction d with
  | primary ok => exact ok
  | member _ ih | newer _ ih | lhs _ ih => exact ih

theorem Direct.unique (d : Direct ctx x y) (other : Direct ctx x z) : y = z := by
  induction d generalizing z with
  | primary => cases other; rfl
  | member _ ih | newer _ ih | lhs _ ih => cases other; apply ih; assumption

theorem Direct.lift (d : Direct ctx x y)
    (base : ∀ path tail, compile ctx.realm ctx.opts y path ctx.cfg tail = .ok (.expr expr)) :
    ∀ path tail, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr expr) := by
  induction d with
  | primary => exact fun _ _ => LogicalAudit.compile_chain (by decide) (base _ _)
  | member _ ih | newer _ ih | lhs _ ih =>
    exact fun _ _ => LogicalAudit.compile_chain (by decide) (ih base _ _)

theorem Direct.name (d : Direct ctx x y)
    (compiled : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e)) :
    e.assignedName = identifierStringValue y := by
  obtain ⟨ps,decoded,base⟩ := Atoms.identifier_program d.checked
  have compiled' := d.lift base path tail
  rw [compiled] at compiled'
  cases compiled'
  simp only [identifierStringValue,decoded,Bind.bind,Option.bind,Syntax.identifierExpr]
  split <;> rename_i size <;> simp only [fromUnits,size,↓reduceDIte] <;> rfl

theorem name_iff (p : Input ctx .LeftHandSideExpression x)
    (typed : Typed ctx x)
    (compiled : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e)) :
    e.assignedName = some s ↔ ∃ y, Direct ctx x y ∧ identifierStringValue y = some s := by
  constructor
  · intro eq
    obtain ⟨_,other,info⟩ := typed path tail
    rw [compiled] at other
    cases other
    have bare : isIdentifierRef x := by
      rw [← info.identifier]
      unfold IR.Expr.assignedName at eq
      split at eq
      · assumption
      · contradiction
    obtain ⟨y,route⟩ := (direct_iff p).mp bare
    exact ⟨y,route,(route.name compiled).symm.trans eq⟩
  · rintro ⟨y,route,stored⟩
    exact (route.name compiled).trans stored

open ReferenceRecords
/-- When the right-hand expression is anonymous the exact decoded
identifier, including escaped spellings, becomes its inferred name. -/
theorem named_evaluation (d : Direct ctx x y)
    (compiled : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e))
    (stored : identifierStringValue y = some s) (rhs : Syntax.Expr)
    (anon : rhs.named ctx.realm = some make) (δ : Dispatch) :
    run δ ((rhs.rhs ctx.realm).evaluate ctx.realm e.assignedName) = run δ (make (.inl (.str s))) := by
  rw [d.name compiled,stored]
  simp only [IR.Expr.rhs_eq,anon]
  rfl

theorem unnamed (p : Input ctx .LeftHandSideExpression x)
    (typed : Typed ctx x) (notDirect : ∀ y, ¬Direct ctx x y)
    (compiled : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e))
    (rhs : Syntax.Expr) (δ : Dispatch) :
    run δ ((rhs.rhs ctx.realm).evaluate ctx.realm e.assignedName) = evaluateValue δ ctx.realm (rhs.eval ctx.realm) := by
  obtain ⟨_,other,info⟩ := typed path tail
  rw [compiled] at other
  cases other
  have no : e.isIdentifierRef = false := by
    rw [info.identifier,Bool.eq_false_iff,ne_eq,direct_iff p]
    exact fun ⟨y,path⟩ => notDirect y path
  rw [LogicalAudit.run_right]
  cases a : rhs.named ctx.realm <;> simp only [LogicalAudit.rightValue,a,no]

end Ecma262.Runtime.ReferenceShape
