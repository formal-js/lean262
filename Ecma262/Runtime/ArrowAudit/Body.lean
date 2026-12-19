module

public import Ecma262.Runtime.ParameterAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open Grammar ASI ParameterAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def bodyGoal (async : Bool) := if async then NT.AsyncConciseBody else NT.ConciseBody
def blockGoal (async : Bool) := if async then NT.AsyncFunctionBody else NT.FunctionBody

/-- After refinement, the expression form retains its AssignmentExpression,
its inherited In bit and its own (not inherited) Yield and Await modes. -/
inductive Body (async : Bool) : Node → Prop where
  | expr (f : Frame) (yieldOff : f.env .Yield = false) (awaitMode : f.env .Await = async)
      (inMode : f.env .In = ρ .In) :
      Body async (.production (bodyGoal async) ts ρ
        [.production .ExpressionBody es σ [f.node .AssignmentExpression]])
  | block (f : Frame) (left : spelling l = [123]) (right : spelling r = [125]) :
      Body async (.production (bodyGoal async) ts ρ [.terminal l,f.node (blockGoal async),.terminal r])

variable {c : Config} {ρ σ : Env} {ts rest span es l u : Stream}
  {a b d tree : Node} {async : Bool} {r : Rule} {f : Frame}

private def plain : List NT := [.ConciseBody,.AsyncConciseBody,.ExpressionBody,.ArrowFunction]

private theorem walk {nt : NT} {xs : List Node} (tag : nt ∈ plain)
    (step : Refines c (.production nt ts ρ xs) tree) :
    ∃ ys, tree = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  have same : RefinesChildren c xs xs := by
    clear step
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons .unchanged ih
  simp only [plain,List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with rfl|rfl|rfl|rfl
  all_goals
    cases step with
    | unchanged => exact ⟨_,rfl,same⟩
    | production below => exact ⟨_,rfl,below⟩
    | assignment _ _ use => simp [Supplemental.assignmentContext] at use

theorem three {nt : NT} (tag : nt ∈ [NT.ConciseBody,.AsyncConciseBody,.ArrowFunction])
    (step : Refines c (.production nt ts ρ [a,b,d]) tree) :
    ∃ x y z, tree = .production nt ts ρ [x,y,z] ∧ Refines c a x ∧ Refines c b y ∧ Refines c d z := by
  have m : nt ∈ plain := by simp [plain] at *; grind
  obtain ⟨_,rfl,below⟩ := walk m step
  cases below with
  | cons x rest =>
    cases rest with
    | cons y tail =>
      cases tail with
      | cons z done => cases done; exact ⟨_,_,_,rfl,x,y,z⟩

private theorem one {nt : NT} (tag : nt ∈ plain)
    (step : Refines c (.production nt ts ρ [a]) tree) :
    ∃ x, tree = .production nt ts ρ [x] ∧ Refines c a x := by
  obtain ⟨_,rfl,below⟩ := walk tag step
  cases below with
  | cons x z => cases z; exact ⟨_,rfl,x⟩

private theorem frame {nt : NT} {xs : List Node}
    (step : Refines c (.production nt ts ρ xs) tree) (mask : List Bool) :
    ∃ f : Frame, restoreSpans mask tree = f.node nt ∧ f.env = ρ := by
  cases step <;> exact ⟨⟨_,_,_⟩,rfl,rfl⟩

private theorem expression (yieldOff : f.env .Yield = false) (awaitMode : f.env .Await = async)
    (inMode : f.env .In = ρ .In)
    (step : Refines c (.production (bodyGoal async) ts ρ
      [.production .ExpressionBody es σ [f.node .AssignmentExpression]]) tree) (mask : List Bool) :
    Body async (restoreSpans mask tree) := by
  obtain ⟨_,rfl,inner⟩ := one (by cases async <;> decide) step
  obtain ⟨a,rfl,sub⟩ := one (by decide) inner
  obtain ⟨g,eq,env⟩ := frame sub mask
  change Body async (.production _ _ _ [.production .ExpressionBody _ _ [restoreSpans mask a]])
  rw [eq]
  exact .expr g (env.symm ▸ yieldOff) (env.symm ▸ awaitMode) (env.symm ▸ inMode)

private theorem block {xs : List Node} (left : spelling l = [123]) (right : spelling u = [125])
    (step : Refines c (.production (bodyGoal async) ts ρ
      [.terminal l,.production (blockGoal async) span σ xs,.terminal u]) tree)
    (mask : List Bool) : Body async (restoreSpans mask tree) := by
  obtain ⟨_,y,_,rfl,x,mid,z⟩ := three (by cases async <;> decide) step
  cases x; cases z
  obtain ⟨g,eq,_⟩ := frame mid (mask.drop l.length)
  change Body async (.production _ _ _ [.terminal l,restoreSpans (mask.drop l.length) y,.terminal u])
  rw [eq]
  exact .block g left right

private theorem expr_rule (rule : r ∈ productions c .ExpressionBody)
    (p : Derivation c (productions c) σ r.rhs ts rest)
    (awaitMode : σ .Await = async) (inMode : σ .In = ρ .In)
    (step : Refines c (.production (bodyGoal async) span ρ
      [.production .ExpressionBody es σ p.forest]) tree) (mask : List Bool) :
    Body async (restoreSpans mask tree) := by
  change _ ∈ rulesExpressionBody at rule
  simp only [rulesExpressionBody,List.mem_singleton] at rule
  subst r
  cases p with
  | call _ _ _ _ z =>
    cases z
    exact expression (f := ⟨_,bindArgs c σ [.pass .In,.off .Yield,.pass .Await],_⟩) rfl awaitMode inMode step mask

theorem body_rule (async : Bool) (rule : r ∈ productions c (bodyGoal async))
    (p : Derivation c (productions c) ρ r.rhs ts rest)
    (step : Refines c (.production (bodyGoal async) span ρ p.forest) tree)
    (mask : List Bool) : Body async (restoreSpans mask tree) := by
  cases async
  all_goals
    first | change r ∈ rulesConciseBody at rule | change r ∈ rulesAsyncConciseBody at rule
    simp only [rulesConciseBody,rulesAsyncConciseBody,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
  all_goals
    cases p <;> rename_i test next
    cases next with
    | call rule _ inner _ last =>
      first
      | cases last with
        | done => exact expr_rule (ρ := ρ) rule inner rfl rfl step mask
      | cases last with
        | word right z =>
          cases z
          exact block (by simp [spelling,test]) (by simp [spelling,right]) step mask

end Ecma262.Runtime.ArrowAudit
