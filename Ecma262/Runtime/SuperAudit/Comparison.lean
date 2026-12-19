module

public import Ecma262.Runtime.SuperAudit.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SuperAudit
open Grammar Contains

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def target := GrammarSymbol.terminal "super"

abbrev Implies (p q : Bool) := p = true → q = true

theorem Implies.or (a : Implies p p') (b : Implies q q') :
    Implies (p || q) (p' || q') := by
  simp only [Implies,Bool.or_eq_true] at *
  exact Or.imp a b

theorem Implies.ite {cond : Prop} [Decidable cond]
    (a : Implies p p') (b : Implies q q') :
    Implies (if cond then p else q) (if cond then p' else q') := by
  split <;> assumption

/-- The direct child test is used only by the default Contains rule.
The symbol-specific methods recurse selectively into the found or
computed component without a new direct child test. -/
def anyMatch (xs : Children) (s : GrammarSymbol) :=
  xs.any fun (child,r) => instanceOf child s || r.found

structure Comparison (q : NT) (xs ys : Children) : Prop where
  same : ∀ nt, has xs nt = has ys nt
  found : ∀ nt, Implies (foundAt xs nt) (foundAt ys nt)
  computed : ∀ nt, Implies (computedAt xs nt) (computedAt ys nt)
  defaultRule : Implies (anyMatch xs (.nt q)) (anyMatch ys target)

variable {q : NT} {xs ys : Children}

theorem Comparison.computedRule (c : Comparison q xs ys) (nt : NT) :
    Implies (Contains.computed nt xs) (Contains.computed nt ys) := by
  unfold Contains.computed
  split <;> repeat' first | apply Implies.or | exact c.computed _ | exact c.found _ | exact id

private structure Queries (s : GrammarSymbol) : Prop where
  arrow : arrowSymbol s = true
  body : (s == .nt .ClassBody) = false
  heritage : (s == .nt .ClassHeritage) = false
  method : (s == .nt .MethodDefinition) = false
  awaitExpr : (s == .nt .AwaitExpression) = false

private theorem queries (kind : Kind q) : Queries (.nt q) := by
  rcases kind with rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem goal : Queries target := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Comparison.searchRule (c : Comparison q xs ys) (kind : Kind q) (nt : NT) :
    Implies (search (.nt q) nt xs) (search target nt ys) := by
  have base := c.defaultRule
  simp only [anyMatch] at base
  have top : Implies (GrammarSymbol.nt q == GrammarSymbol.terminal "super")
      (target == GrammarSymbol.terminal "super") := fun _ => rfl
  obtain ⟨a,b,d,e,f⟩ := queries kind
  simp only [search,Id.run,pure,a,b,d,e,f,goal.arrow,goal.body,goal.heritage,goal.method,
    goal.awaitExpr,c.same,Bool.false_eq_true,ite_false,Bool.true_and,Bool.false_or,Bool.false_and]
  apply Implies.ite id
  split <;> repeat' first
    | apply Implies.ite
    | apply Implies.or
    | exact c.computed _
    | exact c.found _
    | exact base
    | exact top
    | exact id

end Ecma262.Runtime.SuperAudit
