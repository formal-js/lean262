module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Scan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Layouts Chains

def propagated : List NT := Prefixes.core ++ [
  .ClassExpression,.ClassTail,.ClassHeritage,.UpdateExpression,.UnaryExpression,
  .ExponentiationExpression,.MultiplicativeExpression,.AdditiveExpression,.ShiftExpression,
  .RelationalExpression,.EqualityExpression,.BitwiseANDExpression,.BitwiseXORExpression,
  .BitwiseORExpression,.LogicalANDExpression,.LogicalORExpression,.CoalesceExpression,
  .CoalesceExpressionHead,.ShortCircuitExpression]

def audience : List NT := propagated ++ Prefixes.others ++
  [.Identifier,.BindingIdentifier,.CoverAwaitExpressionAndAwaitUsingDeclarationHead,
   .MultiplicativeOperator]

def levelOf : NT → Nat
  | .ShortCircuitExpression | .CoalesceExpression | .CoalesceExpressionHead
  | .LogicalORExpression | .LogicalANDExpression | .BitwiseORExpression
  | .BitwiseXORExpression | .BitwiseANDExpression | .EqualityExpression | .RelationalExpression => 1
  | .ShiftExpression => 2
  | .AdditiveExpression => 3
  | .MultiplicativeExpression | .MultiplicativeOperator => 4
  | _ => 5

def endMode (nt : NT) := if nt == .MultiplicativeOperator then Mode.need else .complete

def starts : NT → Mode → Bool
  | .Identifier,_ | .TemplateLiteral,_ | .SubstitutionTemplate,_ => true
  | .BindingIdentifier,m => m == .complete || m == .generator
  | .ClassTail,m | .ClassHeritage,m | .OptionalChain,m | .MultiplicativeOperator,m =>
    m == .complete
  | .Arguments,m => m == .complete || m == .property
  | _,m => m == .need

def tokenSafe (w : Bool) (m : Mode) (nt : NT) :=
  (possibilities nt).all fun k => action w m k == (.complete,5)

def carries (w : Bool) (parent child : NT) (args : List Argument) : Bool :=
  if child == .CoverAwaitExpressionAndAwaitUsingDeclarationHead then w
  else if propagated.contains child then
    args.contains (.pass .Await) && propagated.contains parent &&
      (args == Holes.args || args == [.pass .In,.pass .Yield,.pass .Await] ||
        args == [.on .In,.pass .Yield,.pass .Await]) ||
    args == [.pass .Yield,.on .Await] && w
  else true

def allows (w : Bool) (parent : NT) (height : Int) (m : Mode) : List Atom → Bool
  | [] => height == 0 && m == endMode parent
  | a :: row =>
    if height = 0 then match a with
      | .word word =>
        let step := action w m (identify word)
        decide (levelOf parent ≤ step.2) && allows w parent (physical word).1 step.1 row
      | .token nt _ =>
        tokenSafe w m nt && allows w parent (lexical nt).1 .complete row
      | .call nt args =>
        audience.contains nt && starts nt m && carries w parent nt args &&
          decide (levelOf parent ≤ levelOf nt) && allows w parent 0 (endMode nt) row
      | _ => false
    else decide (0 < height) && allows w parent (height + (symbol a).1) m row

def modes := [Mode.need,.complete,.property,.generator]

def enabled (w : Bool) (nt : NT) (r : Rule) : Bool :=
  !(propagated.contains nt && r.conditions.contains (.Await,!w))

def checks (c : Config) (w : Bool) (nt : NT) :=
  LexicalAudit.syntactic nt && delta nt == 0 &&
    (nt == .Identifier || (nt == .CoverAwaitExpressionAndAwaitUsingDeclarationHead && !w) ||
      (productions c nt).all fun r => !(enabled w nt r) ||
        modes.all fun m => !(starts nt m) || (forms r.rhs).all (allows w nt 0 m))



set_option smartUnfolding false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem verified (c : Config) (w : Bool) :
    audience.all (checks c w) = true := by cases w <;> rfl

def Aligned (w : Bool) (nt : NT) (env : Env) :=
  (nt = .CoverAwaitExpressionAndAwaitUsingDeclarationHead → w = true) ∧
    (propagated.contains nt = true → env .Await = w)

theorem extendsContext {child : NT} (outer : Aligned w nt env) (h : carries w nt child args) :
    Aligned w child (bindArgs c env args) := by
  unfold carries at h
  split at h
  · rename_i eq
    cases beq_iff_eq.mp eq
    exact ⟨fun _ => h,by intro impossible;contradiction⟩
  rename_i ne
  refine ⟨fun e => (ne (beq_iff_eq.mpr e)).elim,?_⟩
  intro active
  rw [ite_eq_left active] at h
  rcases Bool.or_eq_true_iff.mp h with pass|fixed
  · obtain ⟨prev,forms⟩ := Bool.and_eq_true_iff.mp pass
    have e := outer.2 (Bool.and_eq_true_iff.mp prev).2
    simp only [Bool.or_eq_true,beq_iff_eq] at forms
    rcases forms with (rfl|rfl)|rfl <;> exact e
  · obtain ⟨argsEq,yes⟩ := Bool.and_eq_true_iff.mp fixed
    cases beq_iff_eq.mp argsEq
    exact yes.symm

theorem rowCheck (p : Licensed c nt env ts rest xs) (m : nt ∈ audience)
    (ctx : Aligned w nt env) (allowed : starts nt mode)
    (other : nt ≠ .Identifier) :
    ∃ slots, Fits c env slots xs ∧ allows w nt 0 mode slots = true := by
  have check := List.all_eq_true.mp (verified c w) _ m
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp check
  have syn := (Bool.and_eq_true_iff.mp left).1
  have all := (Bool.or_eq_true_iff.mp right).resolve_left (by
    intro prior
    rcases Bool.or_eq_true_iff.mp prior with id|off
    · exact other (beq_iff_eq.mp id)
    · obtain ⟨e,k⟩ := Bool.and_eq_true_iff.mp off
      rw [ctx.1 (beq_iff_eq.mp e)] at k;contradiction)
  obtain ⟨r,mem,en,_,d,rfl⟩ := p
  have pass : enabled w nt r = true := by
    unfold enabled
    apply (Bool.not_eq_true' _).mpr
    apply Bool.eq_false_iff.mpr
    intro forbidden
    obtain ⟨tracked,flag⟩ := Bool.and_eq_true_iff.mp forbidden
    have arg := en _ _ (List.contains_iff_mem.mp flag)
    rw [ctx.2 tracked] at arg
    cases w <;> contradiction
  have good := List.all_eq_true.mp all r mem
  rw [pass,Bool.not_true,Bool.false_or] at good
  have present : mode ∈ modes := by cases mode <;> decide
  have body := List.all_eq_true.mp good _ present
  rw [allowed,Bool.not_true,Bool.false_or] at body
  obtain ⟨_,k,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn mem)).1
  exact ⟨_,h,List.all_eq_true.mp body _ k⟩

theorem active (m : nt ∈ audience) : LexicalAudit.syntactic nt = true ∧ delta nt = 0 := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (verified {} false) _ m)).1
  exact ⟨(Bool.and_eq_true_iff.mp h).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩

end Ecma262.Runtime.SourceAgreement.Localization.Operators
