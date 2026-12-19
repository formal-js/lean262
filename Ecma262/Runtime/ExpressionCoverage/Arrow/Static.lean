module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Grammar
public import Ecma262.Runtime.FunctionDefinitionAudit.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar SourceCode AnnexC StrictMode ScriptSyntax ArrowAudit
open ParameterAudit (Frame)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {k : NT} {x n head params body : Node}
    {src : Source} {cfg : Config} {strict : Bool} {path : List Nat}
    {ts l u : Stream} {ρ : Env} {f : Frame} {features : Features}

/-- Source checks in addition to Valid. They run once on the definition
and at each fresh statement scope, with that scope's strictness. -/
structure Static (ctx : Context) (x : Node) : Prop where
  checked : checkFunction ctx.cfg x = .ok ()
  bodies : ∀ k head params body, Shape k x head params body →
    validLabelsFor (inner ctx.cfg body) body = true ∧ checkScope body = .ok ()

theorem downward {outer pending : Bool} {y : Node}
    (found : occurrence n path = some x)
    (query : atPath outer n path pending = some strict)
    (slot : x.children[i]? = some y)
    (ordinary : (y.symbol == some .ArrowFormalParameters) = false) :
    atPath outer n (path ++ [i]) pending =
      some (mode (strict || entersStrictFunction x y) y) := by
  induction path generalizing outer pending n with
  | nil =>
    cases found
    change some (mode outer x) = some strict at query
    cases query
    simp [atPath,slot,childStrict,ordinary]
  | cons j rest ih =>
    cases pos : n.children[j]? <;> simp only [occurrence,pos,Bind.bind,Option.bind] at found
    · contradiction
    simp only [atPath,pos,Bind.bind,Option.bind,List.cons_append] at query ⊢
    exact ih found query

theorem outside (ok : Accepted .script features src n)
    (found : occurrence n path = some x)
    (query : atPath (scriptIsStrict n) n path = some strict) :
    let cfg := {Entry.config .script features with strict}
    (match x.symbol with
    | some .FunctionBody => checkScope x
    | some .ClassTail => unless validClassTail x do throw .syntaxError
    | _ => checkFunction cfg x : ModuleResult Unit) = .ok () := by
  have all := ok.errors
  unfold check checkMode at all
  have checked := ((sequence_ok _ _).mp all).1
  have complete := ok.parsed.complete
  unfold checkTreeMode at checked
  simp only [Supplemental.normalize_complete complete,complete,ite_true,sequence_ok] at checked
  exact checked_at checked.2.2 found query

theorem statements (ok : Accepted .script features src n)
    (found : occurrence n path = some (f.node .FunctionBody))
    (query : atPath (scriptIsStrict n) n path = some strict) :
    validLabelsFor {Entry.config .script features with strict} (f.node .FunctionBody) = true ∧
    checkScope (f.node .FunctionBody) = .ok () := by
  refine ⟨?_,outside ok found query⟩
  have all := ok.errors
  unfold check checkMode at all
  have checked := ((sequence_ok _ _).mp all).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have statements := checked.2.1
  unfold validStatements at statements
  simp only [stable,complete,ite_true] at statements
  have checks := checked_at (strict := strict) statements found
  have inherit : (Entry.script.origin.initial n || (Entry.script.config features).moduleGoal ||
      hasUseStrictDirective n) = scriptIsStrict n := by
    simp [scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]
  rw [inherit] at checks
  have here := ((sequence_ok _ _).mp (checks query)).2
  change (if validLabelsFor {Entry.config .script features with strict} (f.node .FunctionBody)
    then .ok () else if StatementErrors.oversizedLabel (f.node .FunctionBody)
    then .error .stringLimit else .error .syntaxError : ModuleResult Unit) = .ok () at here
  split at here
  · assumption
  · split at here <;> contradiction

private theorem sameLabels {x y : Node}
    (eq : ∀ q, Labels.inspect q x {} = Labels.inspect q y {}) :
    validLabelsFor cfg x = validLabelsFor cfg y := by
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,eq]

theorem child_pos {outer : Bool} {y : Node}
    (found : occurrence n path = some x) (query : atPath outer n path = some strict)
    (mem : y ∈ x.children) (ordinary : (y.symbol == some .ArrowFormalParameters) = false)
    (normal : ∀ b, mode b y = b) :
    ∃ p, occurrence n p = some y ∧ atPath outer n p = some (strict || entersStrictFunction x y) := by
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  have hit := downward found query slot ordinary
  rw [normal] at hit
  exact ⟨_,occurrence_append found (suffix := [i]) (by simp [occurrence,slot]),hit⟩

private theorem check_block {async : Bool}
    (ok : Accepted .script features src n)
    (found : occurrence n path = some (f.node (blockGoal async)))
    (query : atPath (scriptIsStrict n) n path = some strict)
    (gen : StatementAudit.Bindings.Retained ctx.grammar (blockGoal async) (f.node (blockGoal async))) :
    validLabelsFor {Entry.config .script features with strict} (f.node (blockGoal async)) = true ∧
    checkScope (f.node (blockGoal async)) = .ok () := by
  cases async
  · exact statements ok found query
  · obtain ⟨g,children,_⟩ := async_block gen
    rcases f with ⟨t,env,xs⟩
    change xs = _ at children
    subst xs
    obtain ⟨p,sub,modeAt⟩ := child_pos found query (.head _) (by rfl)
      (by intro b; cases b <;> rfl)
    have e : entersStrictFunction (Node.production .AsyncFunctionBody t env [g.node .FunctionBody])
        (g.node .FunctionBody) = false := rfl
    change atPath _ _ _ = some (strict || entersStrictFunction
      (Node.production .AsyncFunctionBody t env [g.node .FunctionBody]) (g.node .FunctionBody)) at modeAt
    rw [e,Bool.or_false] at modeAt
    have checks := statements ok sub modeAt
    refine ⟨?_,checks.2⟩
    rw [sameLabels (y := g.node .FunctionBody) (by intro q; exact Bool.or_false _)]
    exact checks.1

theorem block_checks (p : Input ctx k x)
    (ok : Accepted .script features src n)
    (found : occurrence n path = some x) (query : atPath (scriptIsStrict n) n path = some strict)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    let body := block (k == .AsyncArrowFunction) ts ρ l f u
    validLabelsFor (inner {Entry.config .script features with strict} body) body = true ∧
      checkScope body = .ok () := by
  let b := block (k == .AsyncArrowFunction) ts ρ l f u
  have mem : b ∈ x.children := by
    cases form <;> simp [b,Node.children]
  obtain ⟨a,seen,inside⟩ := child_pos found query mem
    (by unfold b; cases k == .AsyncArrowFunction <;> rfl)
    (by unfold b; intro v; cases k == .AsyncArrowFunction <;> cases v <;> rfl)
  rw [form.strictMode.1] at inside
  have index : f.node (blockGoal (k == .AsyncArrowFunction)) ∈ b.children :=
    .tail _ (.head _)
  obtain ⟨q,sub,pos⟩ := child_pos seen inside index
    (by cases k == .AsyncArrowFunction <;> rfl)
    (by intro v; cases k == .AsyncArrowFunction <;> cases v <;> rfl)
  have off : entersStrictFunction b (f.node (blockGoal (k == .AsyncArrowFunction))) = false := by
    unfold b
    cases k == .AsyncArrowFunction <;> rfl
  rw [off,Bool.or_false,Bool.or_comm] at pos
  have checks := check_block (ctx := ctx) ok sub pos (generatedBlock p form)
  have eq : ∀ q, Labels.inspect q b {} = Labels.inspect q (f.node (blockGoal (k == .AsyncArrowFunction))) {} := by
    unfold b
    intro q; cases k == .AsyncArrowFunction <;> exact Bool.or_false _
  refine ⟨(sameLabels eq).trans checks.1,?_⟩
  change checkScope b = _
  have same : checkScope b = checkScope (f.node (blockGoal (k == .AsyncArrowFunction))) := by
    unfold b; cases k == .AsyncArrowFunction <;> rfl
  exact same.trans checks.2

/-- Any arrow occurrence in a checked Script, including nested
definitions. Strictness is the source query at the arrow, independent
of whether an enclosing function or class established it. -/
theorem static_script (p : Input ctx k x) (m : k ∈ kinds)
    (ok : Accepted .script features src n)
    (found : occurrence n path = some x)
    (query : atPath (scriptIsStrict n) n path = some strict)
    (aligned : ctx.cfg = {Entry.config .script features with strict}) :
    Static ctx x := by
  constructor
  · rw [aligned]
    have checked := outside ok found query
    obtain ⟨_,_,_,rfl⟩ := p.shape
    simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact checked
  · intro j hd ps b sh
    have same : k = j := by
      have symbol : x.symbol = some k := by obtain ⟨_,_,_,rfl⟩ := p.shape; rfl
      have target : x.symbol = some j := by cases sh <;> rfl
      exact Option.some.inj (symbol.symm.trans target)
    subst j
    rw [aligned]
    cases sh.bodyForm with
    | expr => cases k == .AsyncArrowFunction <;> exact ⟨rfl,rfl⟩
    | block => exact block_checks p ok found query sh

end Ecma262.Runtime.ExpressionCoverage.Arrow
