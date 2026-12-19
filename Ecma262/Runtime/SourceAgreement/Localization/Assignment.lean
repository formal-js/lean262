module

public import Ecma262.Runtime.SourceAgreement.Shape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar Supplemental

private theorem member (ts : Stream) (env : Env) (xs : List Node)
    (ok : isDestructuring (.production .MemberExpression ts env xs) = true) :
    ∃ s e lit, xs = [.production .PrimaryExpression s e [lit]] ∧
      (lit.symbol == some .ObjectLiteral || lit.symbol == some .ArrayLiteral) = true := by
  unfold isDestructuring at ok
  rw [Node.fold] at ok
  split at ok <;> simp only [Node.production.injEq,reduceCtorEq,false_and,Bool.false_eq_true]
    at * <;> try contradiction
  rename_i eq
  exact ⟨_,_,_,eq.2.2.2,ok⟩

private theorem viaNew (ts : Stream) (env : Env) (xs : List Node)
    (ok : isDestructuring (.production .NewExpression ts env xs) = true) :
    ∃ s e ys, xs = [.production .MemberExpression s e ys] ∧
      isDestructuring (.production .MemberExpression s e ys) = true := by
  unfold isDestructuring at ok
  rw [Node.fold] at ok
  split at ok <;> simp only [Node.production.injEq,reduceCtorEq,false_and,Bool.false_eq_true]
    at * <;> try contradiction
  rename_i vals eq
  rw [eq.2.2.2,Node.foldChildren,Node.foldChildren] at vals
  exact ⟨_,_,_,eq.2.2.2,(List.cons.inj vals).1.trans ok⟩

private theorem lhs (ts : Stream) (env : Env) (xs : List Node)
    (ok : isDestructuring (.production .LeftHandSideExpression ts env xs) = true) :
    ∃ s e ys, xs = [.production .NewExpression s e ys] ∧
      isDestructuring (.production .NewExpression s e ys) = true := by
  unfold isDestructuring at ok
  rw [Node.fold] at ok
  split at ok <;> simp only [Node.production.injEq,reduceCtorEq,false_and,Bool.false_eq_true]
    at * <;> try contradiction
  rename_i vals eq
  rw [eq.2.2.2,Node.foldChildren,Node.foldChildren] at vals
  exact ⟨_,_,_,eq.2.2.2,(List.cons.inj vals).1.trans ok⟩

private theorem single (h : RefinesChildren c [x] ys) : ∃ y, ys = [y] ∧ Refines c x y := by
  cases h with
  | cons head rest => cases rest; exact ⟨_,rfl,head⟩

private theorem primary (h : Refines c (.production .PrimaryExpression ts e [x]) u)
    (ok : (x.symbol == some .ObjectLiteral || x.symbol == some .ArrayLiteral) = true) :
    ∃ y, u = .production .PrimaryExpression ts e [y] ∧
      (y.symbol == some .ObjectLiteral || y.symbol == some .ArrayLiteral) = true := by
  generalize eq : [x] = xs at h
  cases h with
  | unchanged => subst xs;exact ⟨_,rfl,ok⟩
  | production below =>
    subst xs
    obtain ⟨y,rfl,r⟩ := single below
    exact ⟨_,rfl,by rw [←r.symbol]; exact ok⟩
  | grouping cover kind =>
    cases (List.cons.inj eq).1
    rw [kind] at ok
    contradiction
  | assignment _ _ use => simp [assignmentContext] at use

private theorem memberPreserved (h : Refines c (.production .MemberExpression ts e xs) u)
    (ok : isDestructuring (.production .MemberExpression ts e xs) = true) :
    ∃ ys, u = .production .MemberExpression ts e ys ∧
      isDestructuring (.production .MemberExpression ts e ys) = true := by
  cases h with
  | unchanged => exact ⟨_,rfl,ok⟩
  | production below =>
    obtain ⟨s,env,lit,rfl,good⟩ := member _ _ _ ok
    obtain ⟨y,rfl,r⟩ := single below
    obtain ⟨m,rfl,tag⟩ := primary r good
    exact ⟨_,rfl,tag⟩
  | assignment _ _ use => simp [assignmentContext] at use

private theorem newPreserved (h : Refines c (.production .NewExpression ts e xs) u)
    (ok : isDestructuring (.production .NewExpression ts e xs) = true) :
    ∃ ys, u = .production .NewExpression ts e ys ∧
      isDestructuring (.production .NewExpression ts e ys) = true := by
  cases h with
  | unchanged => exact ⟨_,rfl,ok⟩
  | production below =>
    obtain ⟨s,env,ys,rfl,good⟩ := viaNew _ _ _ ok
    obtain ⟨y,rfl,r⟩ := single below
    obtain ⟨m,rfl,tag⟩ := memberPreserved r good
    exact ⟨_,rfl,tag⟩
  | assignment _ _ use => simp [assignmentContext] at use

theorem lhsPreserved (h : Refines c x y) (kind : x.symbol = some .LeftHandSideExpression)
    (ok : isDestructuring x = true) : isDestructuring y = true := by
  cases x with
  | terminal => contradiction
  | token => cases h;exact ok
  | production nt ts e xs =>
    cases Option.some.inj kind
    cases h with
    | unchanged => exact ok
    | production below =>
      obtain ⟨s,env,ys,rfl,good⟩ := lhs _ _ _ ok
      obtain ⟨y,rfl,r⟩ := single below
      obtain ⟨m,rfl,tag⟩ := newPreserved r good
      exact tag
    | assignment _ _ use => simp [assignmentContext] at use

end Ecma262.Runtime.SourceAgreement.Localization
