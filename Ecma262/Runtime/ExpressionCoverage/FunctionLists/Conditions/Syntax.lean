module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Labels
public import Ecma262.Runtime.StatementAudit.Conditional.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Conditional (one two)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000


/-- Reuse the six Series item shapes for leaf statements. No synthetic
wrapper is introduced in the runtime tree or in the compiler path. -/
def leaf (x : Node) : Bool :=
  match x with
  | .production .Statement ts ρ [.production ..] => Series.item (.production .StatementListItem ts ρ [x])
  | _ => false

def arm : Node → Bool
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..)]] =>
    arm l
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..),
        .terminal _,r@(.production .Statement ..)]] =>
    arm l && arm r
  | x => leaf x

def conditional : Node → Bool
  | .production .StatementListItem _ _
      [stmt@(.production .Statement _ _ [.production .IfStatement ..])] => arm stmt
  | _ => false

def direct (x : Node) : Bool := FunctionLists.direct x || conditional x

inductive Arm : Node → Prop where
  | simple (ok : leaf (.production .Statement vs τ [.production k ts ρ xs]) = true) :
      Arm (.production .Statement vs τ [.production k ts ρ xs])
  | single (yes : Arm (.production .Statement a α ls)) :
      Arm (.production .Statement vs τ [.production .IfStatement ts ρ
        (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls))])
  | double (yes : Arm (.production .Statement a α ls)) (no : Arm (.production .Statement b β rs)) :
      Arm (.production .Statement vs τ [.production .IfStatement ts ρ
        (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α ls)
          sep (.production .Statement b β rs))])

variable {ctx : Context} {root x y z : Node} {ts us vs a b kw lp rp sep : Grammar.Stream}
    {ρ σ τ α β : Env} {xs ys zs : List Node} {k : NT} {path : List Nat} {tail : Bool}
    {r : Realm} {cfg : Config} {opts : Options} {yes no : Statement} {test : Syntax.Expr}

theorem arm_of_test {x : Node} (h : arm x = true) : Arm x := by
  rw [arm.eq_def] at h
  split at h
  · exact .single (arm_of_test h)
  · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    exact .double (arm_of_test l) (arm_of_test r)
  · unfold leaf at h
    split at h
    · exact .simple h
    · contradiction
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp <;> omega

theorem Arm.notLabelled (p : Arm x) : isLabelledFunction x = false := by
  cases p with
  | simple yes =>
    simp only [leaf,Series.item] at yes
    split at yes <;> first | contradiction | rfl
  | single | double => rfl

private def varsOnly (sc : Declarations.Result) : Declarations.Result := do
  return .same (← sc).normal.onlyVars

private def combine (a b : Declarations.Result) : Declarations.Result := do
  return (← a).append (← b)

theorem Arm.empty (p : Arm x) : scopes x = .ok (.same {}) := by
  induction p with
  | simple yes =>
    simp only [leaf,Series.item] at yes
    split at yes <;> first | contradiction | rfl
  | single yes ih =>
    change (do return .same (← (do return .same (← scopes _).normal.onlyVars : Declarations.Result)).normal.onlyVars :
      Declarations.Result) = _
    rw [ih];rfl
  | double yes no ih jh =>
    change varsOnly (combine (varsOnly (scopes _)) (varsOnly (scopes _))) = _
    rw [ih,jh];rfl

theorem one_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (ih : ∀ q l, Labels.inspect q (.production .Statement a α xs) l = false) :
    ∀ q l, Labels.inspect q (.production .Statement vs τ [.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))]) l = false := by
  intro q l
  have clear : Labels.illegalBody q (.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,one,Node.children,Node.symbol,left]
  change ((if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) || false)) || false) = false
  rw [clear,ih];rfl

theorem two_closed
    (left : isLabelledFunction (.production .Statement a α xs) = false)
    (right : isLabelledFunction (.production .Statement b β zs) = false)
    (ih : ∀ q l, Labels.inspect q (.production .Statement a α xs) l = false)
    (jh : ∀ q l, Labels.inspect q (.production .Statement b β zs) l = false) :
    ∀ q l, Labels.inspect q (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs)
        sep (.production .Statement b β zs))]) l = false := by
  intro q l
  have clear : Labels.illegalBody q (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp (.production .Statement a α xs)
        sep (.production .Statement b β zs))) = false := by
    cases q <;> first | rfl | simp [Labels.illegalBody,two,Node.children,Node.symbol,left,right]
  change ((if Labels.illegalBody q _ then true else
    (Labels.inspect q (.production .Statement a α xs) (Labels.clearPending q l) ||
     (Labels.inspect q (.production .Statement b β zs) (Labels.clearPending q l) || false))) || false) = false
  rw [clear,ih,jh];rfl

theorem Arm.closed (p : Arm x) : ∀ q l, Labels.inspect q x l = false := by
  induction p with
  | simple yes =>
    simp only [leaf,Series.item] at yes
    split at yes <;> first | contradiction | intros; rfl
  | single yes ih => exact one_closed yes.notLabelled ih
  | double yes no ih jh => exact two_closed yes.notLabelled no.notLabelled ih jh

theorem item_closed (yes : direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  rcases Bool.or_eq_true_iff.mp yes with old|cond
  · exact FunctionLists.item_closed old
  · unfold conditional at cond
    split at cond
    · intro q l
      change (Labels.inspect q _ l || false) = false
      rw [(arm_of_test cond).closed];rfl
    · contradiction

theorem list_closed (yes : items direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  fun_induction items direct x
  · rename_i u e last
    intro q l
    change (Labels.inspect q last l || false) = false
    rw [item_closed yes]
    rfl
  · rename_i u e prior last ih
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    intro q l
    let clear := Labels.clearPending q l
    change (Labels.inspect q prior clear || (Labels.inspect q last clear || false)) = false
    rw [ih a, item_closed b]
    rfl
  · contradiction

theorem ordinary_closed (yes : ordinary direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold ordinary at yes
  split at yes
  · intros; rfl
  · rename_i y
    intro q l
    change ((Labels.inspect q y l || false) || false) = false
    rw [list_closed yes]; rfl
  · contradiction

theorem closed (yes : body direct x = true) : ∀ q l, Labels.inspect q x l = false := by
  unfold body at yes
  split at yes
  all_goals try exact ordinary_closed yes
  all_goals
    rename_i code
    intro q l
    change (Labels.inspect q code l || false) = false
    rw [ordinary_closed yes]
    rfl

theorem labels (yes : body direct x = true) (cfg : Config) : validLabelsFor cfg x = true := by
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,closed yes]
  rfl



theorem contains_old (yes : items FunctionLists.direct x = true) : items direct x = true := by
  fun_induction items FunctionLists.direct x
  · rw [items,direct,yes];rfl
  · rename_i ih
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    rw [items,ih a,direct,b]
    rfl
  · contradiction

private theorem ordinary_old (yes : ordinary FunctionLists.direct x = true) : ordinary direct x = true := by
  unfold ordinary at yes
  split at yes <;> first | contradiction | rfl | exact contains_old yes

theorem old (yes : body FunctionLists.direct x = true) : body direct x = true := by
  unfold body at yes ⊢
  split at yes <;> exact ordinary_old yes


end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Conditions
