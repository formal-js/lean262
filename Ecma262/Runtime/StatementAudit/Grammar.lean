module

public import Ecma262.Runtime.SourceAgreement.Localization.Projection
public import Ecma262.Grammar.ASI

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ASI SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def wrappers : List NT :=
  [.StatementListItem,.Statement,.Declaration,.HoistableDeclaration,.BreakableStatement,.IterationStatement]

def leaves : List NT :=
  [.BlockStatement,.VariableStatement,.EmptyStatement,.ExpressionStatement,.IfStatement,
    .ContinueStatement,.BreakStatement,.ReturnStatement,.WithStatement,.LabelledStatement,
    .ThrowStatement,.TryStatement,.DebuggerStatement,.SwitchStatement,.DoWhileStatement,
    .WhileStatement,.ForStatement,.ForInOfStatement,.LexicalDeclaration,.ClassDeclaration,
    .FunctionDeclaration,.GeneratorDeclaration,.AsyncFunctionDeclaration,.AsyncGeneratorDeclaration]

/-- The grammar parameters at each chain production are retained, as
is the guard that permits a return only inside a function body. -/
def Edge (c : Config) (nt : NT) (ρ : Env) (k : NT) (σ : Env) : Prop :=
  ∃ rule ∈ productions c nt, ∃ args, rule.rhs = [.call k args] ∧
    σ = bindArgs c ρ args ∧ ∀ p b, (p,b) ∈ rule.conditions → ρ p = b

/-- Keep the actual production and its suffix for every leaf. At a
restored site the marks are those passed to that subtree by ASI. -/
inductive Raw (c : Config) : Node → Prop where
  | licensed (derivation : Licensed c nt ρ ts rest xs) (excluded : nt ≠ .ReturnStatement) (off : ρ .Return = false) :
      Raw c (.production nt ts ρ xs)

def Origin (c : Config) (x : Node) : Prop :=
  ∃ raw refined marks, Raw c raw ∧ Refines c raw refined ∧ x = restoreSpans marks refined

inductive Chain (c : Config) (ev : Node → Prop) : NT → Node → Prop where
  | base (member : nt ∈ leaves) (origin : ev (.production nt ts ρ xs)) : Chain c ev nt (.production nt ts ρ xs)
  | wrap (ntOk : nt ∈ wrappers) (edge : Edge c nt ρ k σ)
      (nested : Chain c ev k (.production k us σ ys)) :
      Chain c ev nt (.production nt ts ρ [.production k us σ ys])

variable {c : Config} {nt : NT} {ts rest : Grammar.Stream} {ρ : Env} {xs : List Node}

private def simple (r : Rule) : Bool :=
  match r.rhs with
  | [.call k _] => (wrappers ++ leaves).contains k
  | _ => false

private theorem rows (m : nt ∈ wrappers) : (productions c nt).all simple = true := by
  simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem child (m : nt ∈ wrappers) (p : Licensed c nt ρ ts rest xs) :
    ∃ k us σ ys suffix, xs = [.production k us σ ys] ∧ Edge c nt ρ k σ ∧
      (k ∈ wrappers ∨ k ∈ leaves) ∧ Licensed c k σ us suffix ys := by
  obtain ⟨r,rule,guard,_,d,forest⟩ := p
  have layout := List.all_eq_true.mp (rows (c := c) m) r rule
  unfold simple at layout
  split at layout
  next k args eq =>
    revert forest; revert d; rw [eq]; intro d forest
    generalize ts ++ rest = input at d forest
    cases d with
    | call member enabled sub check last =>
      cases last
      exact ⟨_,_,_,_,_,forest.symm,⟨_,rule,_,eq,rfl,guard⟩,
        List.mem_append.mp (List.contains_iff_mem.mp layout),_,member,enabled,check,sub,rfl⟩
  next => contradiction

private def safeEdge (c : Config) (row : Rule) : Bool :=
  match row.rhs with
  | [.call k args] =>
    !bindArgs c (fun _ => false) args .Return &&
      (k != .ReturnStatement || row.conditions.contains (.Return,true))
  | _ => false

theorem Edge.script (w : nt ∈ wrappers) (e : Edge c nt ρ k σ) (off : ρ .Return = false) :
    σ .Return = false ∧ k ≠ .ReturnStatement := by
  have table : (productions c nt).all (safeEdge c) = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨r,m,args,eq,rfl,enabled⟩ := e
  have safe := List.all_eq_true.mp table r m
  simp [safeEdge,eq] at safe
  refine ⟨?_,?_⟩
  · simpa only [bindArgs,off] using safe.1
  · rintro rfl
    have pos := enabled _ _ (safe.2.resolve_left (by simp))
    exact Bool.noConfusion (off.symm.trans pos)

theorem generated {nt : NT} {ts rest : Grammar.Stream} {ρ : Env} {xs : List Node} (m : nt ∈ wrappers ∨ nt ∈ leaves) (p : Licensed c nt ρ ts rest xs)
    (safe : ρ .Return = false ∧ nt ≠ .ReturnStatement) :
    Chain c (Raw c) nt (.production nt ts ρ xs) := by
  rcases m with m|m
  · obtain ⟨k,us,σ,ys,suffix,eq,edge,mem,sub⟩ := child m p
    rw [eq]
    exact .wrap m edge (generated mem sub (edge.script m safe.1))
  · exact .base m (.licensed p safe.2 safe.1)
termination_by sizeOf xs
decreasing_by simp [eq]; omega

inductive Items (c : Config) (ev : Node → Prop) : Node → Prop where
  | first (one : Chain c ev .StatementListItem x) :
      Items c ev (.production .StatementList src env [x])
  | more (prior : Items c ev prev) (one : Chain c ev .StatementListItem x) :
      Items c ev (.production .StatementList src env [prev,x])

inductive Script (c : Config) (ev : Node → Prop) : Node → Prop where
  | empty : Script c ev (.production .Script src env [])
  | body (items : Items c ev list) : Script c ev (.production .Script src env
      [.production .ScriptBody us σ [list]])

theorem items {ts rest : Grammar.Stream} {ρ : Env} {xs : List Node}
    (p : Licensed c .StatementList ρ ts rest xs) (off : ρ .Return = false) :
    Items c (Raw c) (.production .StatementList ts ρ xs) := by
  obtain ⟨r,rule,_,_,d,forest⟩ := p
  generalize ts ++ rest = input at d forest
  change r ∈ rulesStatementList at rule
  simp only [rulesStatementList,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases d with
    | call rule guard sub check done =>
      cases done
      rw [←forest]
      exact .first (generated (.inl (.head _)) ⟨_,rule,guard,check,sub,rfl⟩ ⟨off,by decide⟩)
  · cases d with
    | call row allow inner valid last =>
      cases last with
      | call rule guard sub check done =>
        cases done
        rw [←forest]
        exact .more (items ⟨_,row,allow,valid,inner,rfl⟩ off)
          (generated (.inl (.head _)) ⟨_,rule,guard,check,sub,rfl⟩ ⟨off,by decide⟩)
termination_by sizeOf xs
decreasing_by rw [←forest]; simp [Derivation.forest]; omega

theorem script (d : Parse c .Script [] ts) : Script c (Raw c) (root d) := by
  cases d with
  | call rule _ s _ done =>
    cases done
    simp only [root]
    generalize _ ++ [] = stream at s
    change _ ∈ rulesScript at rule
    simp only [rulesScript,List.mem_singleton] at rule
    cases rule
    cases s with
    | skip d => cases d; exact .empty
    | take d =>
      cases d with
      | call row _ body _ done =>
        cases done
        change _ ∈ rulesScriptBody at row
        simp only [rulesScriptBody,List.mem_singleton] at row
        cases row
        simp only [Derivation.forest]
        generalize _ ++ [] = stream at body
        cases body with
        | call member guard deriv check next =>
          cases next
          exact .body (items ⟨_,member,guard,check,deriv,rfl⟩ rfl)

private theorem structure_preserved (step : Refines c (.production nt ts ρ xs) y)
    (kind : nt ∈ [.Script,.ScriptBody,.StatementList] ++ wrappers) :
    ∃ ys, y = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  simp only [wrappers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases step with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production sub => exact ⟨_,rfl,sub⟩
    | assignment _ _ context => simp [Supplemental.assignmentContext] at context

theorem Chain.restored (form : Chain c (Raw c) nt x) (step : Refines c x y)
    (marks : List Bool) : Chain c (Origin c) nt (restoreSpans marks y) := by
  induction form generalizing y marks with
  | base m deriv =>
    obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv step
    exact .base m ⟨_,_,marks,deriv,step,rfl⟩
  | wrap m edge _ ih =>
    obtain ⟨_,rfl,sub⟩ := structure_preserved step (List.mem_append.mpr (.inr m))
    cases sub with
    | cons head last =>
      cases last
      obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv head
      exact .wrap m edge (ih head marks)

theorem Items.restored (form : Items c (Raw c) x) (step : Refines c x y)
    (marks : List Bool) : Items c (Origin c) (restoreSpans marks y) := by
  induction form generalizing y marks with
  | first one =>
    obtain ⟨_,rfl,sub⟩ := structure_preserved step (by simp)
    cases sub with
    | cons head last =>
      cases last
      exact .first (one.restored head marks)
  | more prior one ih =>
    obtain ⟨_,rfl,sub⟩ := structure_preserved step (by simp)
    cases sub with
    | cons head tail =>
      cases tail with
      | cons end' last =>
        cases last
        exact .more (ih head marks) (one.restored end' (marks.drop (Node.span _).length))

theorem source (parse : RefinedText c .Script [] src tree) : Script c (Origin c) tree := by
  cases parse with
  | parsed lex d steps refined =>
    have form := script d
    have step := refined.refines
    generalize root d = n at form step
    cases form with
    | empty =>
      obtain ⟨_,rfl,sub⟩ := structure_preserved step (by simp)
      cases sub; exact .empty
    | body items =>
      obtain ⟨_,rfl,sub⟩ := structure_preserved step (by simp)
      cases sub with
      | cons body last =>
        cases last
        obtain ⟨_,rfl,kids⟩ := structure_preserved body (by simp)
        cases kids with
        | cons list done =>
          cases done
          exact .body (items.restored list _)

end Ecma262.Runtime.StatementAudit
