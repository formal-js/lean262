module

public import Ecma262.Runtime.ExpressionCoverage.Typed
public import Ecma262.Runtime.OperatorsAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Unary
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open OperatorsAudit (unaryText updateText)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {ctx : Context} {k j : NT} {x y : Node} {xs : List Node}
    {ts us w : Stream} {ρ σ : Env} {path : List Nat} {tail inc : Bool}
    {op : Runtime.Unary} {e : Syntax.Expr}

def kinds := [NT.UnaryExpression,.UpdateExpression]
def childKinds := [NT.UnaryExpression,.UpdateExpression,.LeftHandSideExpression,.AwaitExpression]
def levels := kinds ++ [.AwaitExpression]

def Ready (ctx : Context) (x : Node) :=
  ∀ y ∈ x.children, ∀ j ∈ childKinds, Input ctx j y → Typed ctx y

inductive Form (c : Config) : NT → List Node → Prop
  | chain (m : parent ∈ kinds) (sub : operand ∈ childKinds) (p : Retained c operand node) :
      Form c parent [node]
  | unary (u : Runtime.Unary) (text : spelling word = unaryText u) (p : Retained c .UnaryExpression node) :
      Form c .UnaryExpression [.terminal word,node]
  | pre (plus : Bool) (text : spelling word = updateText plus) (p : Retained c .UnaryExpression node) :
      Form c .UpdateExpression [.terminal word,node]
  | post (plus : Bool) (text : spelling word = updateText plus) (p : Retained c .LeftHandSideExpression node) :
      Form c .UpdateExpression [node,.terminal word]
  | awaited (text : spelling word = [97,119,97,105,116]) (p : Retained c .UnaryExpression node) :
      Form c .AwaitExpression [.terminal word,node]

theorem unary_row (a : row ∈ rows c .UnaryExpression)
    (h : Row c row xs) (complete : fullyRefined (.production .UnaryExpression ts ρ xs) = true) :
    Form c .UnaryExpression xs := by
  change row ∈ [_,_,_,_,_,_,_,_,_] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases h with | call sub rest => cases rest; exact .chain (by decide) (by decide) sub
  case' inr.inr.inr.inr.inr.inr.inr.inr =>
    cases h with
    | call _ rest =>
      cases rest
      change false = true at complete
      contradiction
  all_goals
    cases h
    rename_i text rest
    cases rest
    rename_i sub last
    cases last
  · exact .unary .delete text sub
  · exact .unary .void text sub
  · exact .unary .typeOf text sub
  · exact .unary .plus text sub
  · exact .unary .minus text sub
  · exact .unary .complement text sub
  · exact .unary .negation text sub


theorem update_row (a : row ∈ rows c .UpdateExpression)
    (h : Row c row xs) : Form c .UpdateExpression xs := by
  change row ∈ [_,_,_,_,_] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl
  · cases h with | call sub rest => cases rest; exact .chain (by decide) (by decide) sub
  · cases h with | call sub rest =>
      cases rest with | word text last => cases last; exact .post true text sub
  · cases h with | call sub rest =>
      cases rest with | word text last => cases last; exact .post false text sub
  · cases h with | word text rest =>
      cases rest with | call sub last => cases last; exact .pre true text sub
  · cases h with | word text rest =>
      cases rest with | call sub last => cases last; exact .pre false text sub

theorem forms (m : k ∈ levels) (a : row ∈ rows c k) (h : Row c row xs)
    (complete : fullyRefined (.production k ts ρ xs) = true) : Form c k xs := by
  simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact unary_row a h complete
  · exact update_row a h
  · change row ∈ [_] at a
    cases List.mem_singleton.mp a
    cases h with | word text rest =>
      cases rest with | call sub last => cases last; exact .awaited text sub


/-- Supplemental await is licensed by its own parse, replacing the
cover on exactly its token span. A remaining cover was excluded above
by the fullyRefined check. -/
theorem supplemental (d : Parse c .AwaitExpression args ts)
    (step : Refines c (root d) x) (mask : List Bool) :
    Retained c .AwaitExpression (restoreSpans mask x) := by
  cases d with
  | call m en sub check last =>
    cases last
    simp only [root,List.append_nil] at step
    exact .make ⟨_,m,en,check,sub,rfl⟩ step mask

theorem grammar (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels) :
    Form ctx.grammar k xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact forms m mem (StatementAudit.Bindings.project f (StatementAudit.unchanged _) _) p.valid.complete
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact forms m mem (StatementAudit.Bindings.project f below _) p.valid.complete
    | awaitExpression _ _ d sub =>
      cases eq
      exact .chain (by decide) (by decide) (supplemental d sub mask)
    | assignment _ _ context =>
      simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem child (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels)
    (children : Ready ctx (.production k ts ρ xs)) (member : x ∈ xs) (sub : j ∈ childKinds)
    (gen : Retained ctx.grammar j x) : Typed ctx x := by
  refine children x member j sub ⟨gen,p.valid.child member ?_⟩
  intro rest
  simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> cases x <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl

theorem local_valid (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels) :
    validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web (.production k ts ρ xs) = true := by
  have mode : StrictMode.mode ctx.cfg.strict (.production k ts ρ xs) = ctx.cfg.strict := by
    simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl
  have good := p.valid.here
  rw [mode] at good
  exact good.1

end Ecma262.Runtime.ExpressionCoverage.Unary
