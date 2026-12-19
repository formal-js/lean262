module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Branches

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Layouts Chains

def generatorWord : Word := [121,105,101,108,100]
def arrowWord : Word := [61,62]
def asyncWord : Word := [97,115,121,110,99]

private def tracked := Prefixes.core ++ [
  NT.UpdateExpression,.UnaryExpression,.ExponentiationExpression,.MultiplicativeExpression,
  .AdditiveExpression,.ShiftExpression,.RelationalExpression,.EqualityExpression,
  .BitwiseANDExpression,.BitwiseXORExpression,.BitwiseORExpression,.LogicalANDExpression,
  .LogicalORExpression,.CoalesceExpression,.CoalesceExpressionHead,.ShortCircuitExpression]

private def startsHere (block : Bool) :=
  tracked ++ Prefixes.others ++ [.Identifier,.CoverAwaitExpressionAndAwaitUsingDeclarationHead] ++
  if block then [] else [.AssignmentExpression,.ConditionalExpression,.ArrowFunction,
    .ArrowParameters,.BindingIdentifier,.AsyncArrowFunction,.YieldExpression]

private def permits (block : Bool) (k : Categories.Kind) :=
  k != kind arrowWord && (!block || k != kind generatorWord)

private def validHead (block : Bool) (nt : NT) : List Atom → Bool
  | .word w :: _ => permits block (kind w)
  | .token child _ :: _ => (possibilities child).all (permits block)
  | .call child args :: _ => (startsHere block).contains child &&
    (!block || !tracked.contains child ||
      (tracked.contains nt && (args == Holes.args || args == [.pass .In,.pass .Yield,.pass .Await]
        || args == [.on .In,.pass .Yield,.pass .Await])))
  | _ => false

private def headCheck (c : Config) (block : Bool) (nt : NT) :=
  LexicalAudit.syntactic nt && (nt == .Identifier || (productions c nt).all fun r =>
    block && tracked.contains nt && r.conditions.contains (.Yield,false) ||
      (forms r.rhs).all (validHead block nt))



set_option smartUnfolding false
set_option maxRecDepth 8192
private theorem checked (c : Config) (b : Bool) :
    (startsHere b).all (headCheck c b) = true := by cases b <;> rfl

private theorem leading (p : Licensed c nt env ts rest xs) (m : nt ∈ startsHere block)
    (ctx : block = true → tracked.contains nt = true → env .Yield = true) :
    ∃ t tail, ts = t :: tail ∧ permits block (kind (spellingOf t)) = true := by
  obtain ⟨syn,k⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked c block) _ m)
  rcases Bool.or_eq_true_iff.mp k with ident|other
  · cases beq_iff_eq.mp ident
    obtain ⟨t,rfl,label⟩ := Categories.identifier p
    exact ⟨t,_,rfl,by unfold spellingOf;rw [label];cases block <;> rfl⟩
  have h : ∃ row, Fits c env row xs ∧ validHead block nt row = true := by
    obtain ⟨r,mem,en,_,d,rfl⟩ := p
    have good := List.all_eq_true.mp other _ mem
    have keep := (Bool.or_eq_true_iff.mp good).resolve_left (by
      intro skip
      obtain ⟨prior,off⟩ := Bool.and_eq_true_iff.mp skip
      obtain ⟨on,tracked'⟩ := Bool.and_eq_true_iff.mp prior
      exact Bool.noConfusion ((ctx on tracked').symm.trans (en _ _ (List.contains_iff_mem.mp off))))
    obtain ⟨_,inside,fit⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn mem)).1
    exact ⟨_,fit,List.all_eq_true.mp keep _ inside⟩
  obtain ⟨_,f,test⟩ := h
  rw [←p.span]
  cases f with
  | done => contradiction
  | word t _ => exact ⟨_,_,rfl,test⟩
  | token =>
    cases (p.children syn).head with
    | token cat parsed => exact ⟨_,_,rfl,List.all_eq_true.mp test _ (Categories.member cat parsed)⟩
  | @call child args _ _ _ _ _ _ lic more =>
    obtain ⟨mem,transfer⟩ := Bool.and_eq_true_iff.mp test
    have next : block = true → tracked.contains child = true →
        bindArgs c env args .Yield = true := by
      intro on yes
      simp only [on,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
        beq_iff_eq] at transfer
      obtain ⟨parent,(rfl|rfl)|rfl⟩ := transfer <;> exact ctx on parent
    obtain ⟨t,tail,rfl,ok⟩ := leading lic (List.contains_iff_mem.mp mem) next
    exact ⟨_,_,rfl,ok⟩
termination_by sizeOf xs
decreasing_by subst_vars;simp;omega

theorem noArrow (p : Licensed c .AssignmentExpression env ts rest xs) :
    ∃ t tail, ts = t :: tail ∧ spellingOf t ≠ arrowWord := by
  obtain ⟨t,_,rfl,ok⟩ := leading p (block := false) (by decide) (by simp)
  exact ⟨_,_,rfl,fun eq => by rw [eq] at ok;contradiction⟩

def Normal (env : Env) (ts : Stream) :=
  env .Yield = true → ∀ t tail, ts = t :: tail → spellingOf t ≠ generatorWord

theorem normal (p : Licensed c nt env ts rest xs)
    (m : nt ∈ startsHere true) : Normal env ts := by
  intro active t tail eq bad
  obtain ⟨v,_,e,ok⟩ := leading p m (fun _ _ => active)
  cases e.symm.trans eq
  rw [bad] at ok
  contradiction

theorem Normal.append (h : Normal env ts) (ne : ts ≠ []) (suffix : Stream) :
    Normal env (ts ++ suffix) := by
  intro active t tail eq
  cases ts with
  | nil => contradiction
  | cons =>
    cases eq
    exact h active _ _ rfl

def Yielding (env : Env) (ts : Stream) :=
  env .Yield = true ∧ ∃ t tail, ts = t :: tail ∧ spellingOf t = generatorWord ∧
    ∀ u us, tail = u :: us → spellingOf u ≠ arrowWord

theorem Normal.ordinary (h : Normal env ts) : ¬ Yielding env ts := by
  rintro ⟨on,t,tail,e,key,_⟩
  exact h on t tail e key

end Ecma262.Runtime.SourceAgreement.Localization.Operators
