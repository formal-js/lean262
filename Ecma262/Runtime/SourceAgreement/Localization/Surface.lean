module

public import Ecma262.Runtime.SourceAgreement.Localization.Counter

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Counter
open Grammar LexicalAudit Nesting Categories

def balanced : NT → Bool
  | .IdentifierReference | .BindingIdentifier | .Identifier
  | .PrimaryExpression | .CoverParenthesizedExpressionAndArrowParameterList | .Literal
  | .ArrayLiteral | .ObjectLiteral | .TemplateLiteral
  | .SubstitutionTemplate | .MemberExpression | .SuperProperty
  | .MetaProperty | .NewTarget | .ImportMeta
  | .NewExpression | .CallExpression | .SuperCall
  | .ImportCall | .Arguments | .OptionalExpression
  | .OptionalChain | .LeftHandSideExpression | .UpdateExpression
  | .UnaryExpression | .CoverAwaitExpressionAndAwaitUsingDeclarationHead | .ExponentiationExpression
  | .MultiplicativeExpression | .MultiplicativeOperator | .AdditiveExpression
  | .ShiftExpression | .RelationalExpression | .EqualityExpression
  | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
  | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpression
  | .CoalesceExpressionHead | .ShortCircuitExpression | .ConditionalExpression
  | .AssignmentExpression | .AssignmentOperator | .Expression
  | .FunctionExpression | .ArrowFunction | .ArrowParameters
  | .ConciseBody | .ExpressionBody | .GeneratorExpression
  | .YieldExpression | .AsyncGeneratorExpression | .ClassExpression
  | .ClassTail | .ClassHeritage | .AsyncFunctionExpression
  | .AsyncArrowFunction | .AsyncConciseBody | .AsyncArrowBindingIdentifier
  | .CoverCallExpressionAndAsyncArrowHead => true
  | _ => false

def action (d : Int) (k : Nat) : Atom → Option (Int × Nat)
  | .call nt _ =>
    if (decide (0 < d) || (d == 0 && balanced nt)) then some (d + delta nt,k) else none
  | .token nt args =>
    if args.isEmpty && (possibilities nt).all (fun x => step d k x == some k)
    then some (d + (Nesting.lexical nt).1,k) else none
  | .word w => (step d k (kind w)).map fun n => (d + (physical w).1,n)
  | .opt a => if action d k a == some (d,k) then some (d,k) else none
  | _ => some (d,k)

def test (d : Int) (k : Nat) : List Atom → Bool
  | [] => k == 0
  | a :: rest =>
    match action d k a with
    | none => false
    | some (next,count) => test next count rest

def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
    let nt := NT.ofNat i
    !(balanced nt) || (productions c nt).all fun r => test 0 0 r.rhs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
theorem checked (c : Config) : verify c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem rule (syn : syntactic nt = true) (yes : balanced nt = true)
    (m : r ∈ productions c nt) : test 0 0 r.rhs = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1];omega
  have cert := List.all_eq_true.mp (checked c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  simp only [eq,yes,Bool.not_true,Bool.false_or] at cert
  exact List.all_eq_true.mp cert _ m

private theorem enabled (h : test d k (a :: rest) = true) :
    ∃ next count, action d k a = some (next,count) ∧ test next count rest = true := by
  rw [test] at h
  split at h
  · contradiction
  · exact ⟨_,_,by assumption,h⟩

private theorem visit (p : Derivation c (productions c) env body ts rest)
    (syn : body.all syntaxAtoms = true) (ok : test d k body = true) :
    walk d k (p.forest.flatMap Node.span) = some 0 := by
  induction p generalizing d k with
  | done =>
    have e : k = 0 := beq_iff_eq.mp ok
    rw [e];rfl
  | char | chars => simp [syntaxAtoms] at syn
  | look _ _ ih | noLT _ _ ih => exact ih (Bool.and_eq_true_iff.mp syn).2 ok
  | take _ ih =>
    obtain ⟨_,_,a,h⟩ := enabled ok
    rw [action] at a
    split at a
    · rename_i yes
      cases a
      exact ih syn (by rw [test,beq_iff_eq.mp yes];exact h)
    · contradiction
  | skip _ ih =>
    obtain ⟨_,_,a,h⟩ := enabled ok
    rw [action] at a
    split at a
    · cases a;exact ih (Bool.and_eq_true_iff.mp syn).2 h
    · contradiction
  | word eq _ ih =>
    obtain ⟨_,_,a,h⟩ := enabled ok
    rw [action,←eq] at a
    cases stepEq : step d k _ with
    | none => rw [stepEq] at a;contradiction
    | some value =>
      rw [stepEq] at a
      cases a
      rw [Derivation.forest,List.flatMap_cons,Node.span,List.singleton_append,walk,label,stepEq]
      exact ih (Bool.and_eq_true_iff.mp syn).2 h
  | @token _ _ args _ _ _ t sub _ _ ih =>
    obtain ⟨_,_,a,h⟩ := enabled ok
    rw [action] at a
    split at a
    · rename_i yes
      cases a
      obtain ⟨off,allowed⟩ := Bool.and_eq_true_iff.mp yes
      cases List.isEmpty_iff.mp off
      have active := (Bool.and_eq_true_iff.mp syn).1
      obtain ⟨parsed⟩ := Ecma262.Runtime.SourceAgreement.Localization.Spread.token sub
      have valid := member (List.contains_iff_mem.mp active) parsed
      have good := beq_iff_eq.mp (List.all_eq_true.mp allowed _ valid)
      rw [Derivation.forest,List.flatMap_cons,Node.span,List.singleton_append,walk,label,good,stamp,
        lexical_sound active sub]
      exact ih (Bool.and_eq_true_iff.mp syn).2 h
    · contradiction
  | @call nt _ env args part tail _ _ mem en sub check _ first second =>
    obtain ⟨_,_,a,h⟩ := enabled ok
    rw [action] at a
    split at a
    · rename_i yes
      cases a
      have active : syntactic nt = true := (Bool.and_eq_true_iff.mp syn).1
      have lic : Licensed c nt (bindArgs c env args) part tail sub.forest := ⟨_,mem,en,check,sub,rfl⟩
      have through : walk d k part = some k := by
        rcases Bool.or_eq_true_iff.mp yes with pos|base
        · exact nested (Enclosure.nonnegative active lic) (of_decide_eq_true pos) k
        · obtain ⟨zero,safe⟩ := Bool.and_eq_true_iff.mp base
          cases beq_iff_eq.mp zero
          have inner := first (Bool.and_eq_true_iff.mp (syntax_rule active mem)).1 (rule active safe mem)
          rw [List.append_cancel_right sub.forest_span] at inner
          simpa only [Nat.zero_add] using shift inner k
      rw [Derivation.forest,List.flatMap_cons,Node.span,append,through,(summary lic active).balance]
      exact second (Bool.and_eq_true_iff.mp syn).2 h
    · contradiction

theorem complete (yes : balanced nt = true) (syn : syntactic nt = true)
    (h : Licensed c nt env ts rest xs) : walk 0 0 ts = some 0 := by
  obtain ⟨_,m,_,_,p,rfl⟩ := h
  have result := visit p (Bool.and_eq_true_iff.mp (syntax_rule syn m)).1 (rule syn yes m)
  rwa [List.append_cancel_right p.forest_span] at result

end Ecma262.Runtime.SourceAgreement.Localization.Counter
