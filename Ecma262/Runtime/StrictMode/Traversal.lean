module

public import Ecma262.Grammar.SourceCode
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AnnexC
open Grammar Grammar.StrictMode

/-- Occurrences use exactly the indices supplied to IsStrict, including
terminals. Equal text at two paths need not have the same strictness. -/
def occurrence (root : Node) : List Nat → Option Node
  | [] => some root
  | i :: rest => do occurrence (← root.children[i]?) rest

private def visit (check : Bool → Node → Except ε Unit) (node : Node)
    (below : List (Bool → Bool → Except ε Unit)) (outer pending : Bool) : Except ε Unit := do
  let strict := mode outer node
  check strict node
  for (child, walk) in node.children.zip below do
    walk (strict || childStrict pending node child)
      (if strict then false else pendingArrow node child)

theorem sequence_ok (p q : Except ε Unit) :
    (do p; q : Except ε Unit) = .ok () ↔ p = .ok () ∧ q = .ok () := by
  cases p with
  | error _ => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
  | ok u => cases u; exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

private theorem visits_ok (check : Bool → Node → Except ε Unit) (n : Node) (a b : Bool) :
    n.fold (visit check) a b = .ok () ↔
      check (mode a n) n = .ok () ∧
      ∀ child ∈ n.children, child.fold (visit check) (mode a n || childStrict b n child)
        (if mode a n then false else pendingArrow n child) = .ok () := by
  have shape : n.fold (visit check) = visit check n (n.children.map (Node.fold (visit check))) := by
    cases n <;> simp only [Node.fold,Node.children,Supplemental.fold_children,List.map_nil]
  have many (xs : List Node) :
      (do
        for (child, run) in xs.zip (xs.map (Node.fold (visit check))) do
          run (mode a n || childStrict b n child)
            (if mode a n then false else pendingArrow n child) : Except ε Unit) = .ok () ↔
      ∀ child ∈ xs, child.fold (visit check) (mode a n || childStrict b n child)
        (if mode a n then false else pendingArrow n child) = .ok () := by
    induction xs with
    | nil => simp; rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons,List.forall_mem_cons]
      cases h : x.fold (visit check) (mode a n || childStrict b n x)
        (if mode a n then false else pendingArrow n x) with
      | ok u =>
        cases u
        exact ⟨fun h => ⟨rfl,ih.mp h⟩,fun h => ih.mpr h.2⟩
      | error e => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
  rw [shape]
  change (do check (mode a n) n; _ : Except ε Unit) = .ok () ↔ _
  rw [sequence_ok]
  exact and_congr_right fun _ => many _

/-- Success of the executable visitor certifies the check at every
occurrence, at the mode returned by the independent path query. -/
theorem checked_at {check : Bool → Node → Except ε Unit} {root node : Node} {outer strict : Bool}
    {path : List Nat} (success : forEachWithMode outer root check = .ok ())
    (found : occurrence root path = some node)
    (query : atPath outer root path = some strict) :
    check strict node = .ok () := by
  suffices go : ∀ root path outer pending,
      Node.fold (visit check) root outer pending = .ok () →
      occurrence root path = some node → atPath outer root path pending = some strict →
      check strict node = .ok () from go root path outer false success found query
  intro tree indices
  induction indices generalizing tree with
  | nil =>
    intro a b valid here state
    cases here
    cases state
    exact ((visits_ok check _ _ _).mp valid).1
  | cons i rest ih =>
    intro a b valid here state
    cases slot : tree.children[i]? with
    | none => simp [occurrence,slot] at here
    | some child =>
      simp only [occurrence,slot] at here
      simp only [atPath,slot] at state
      exact ih child _ _ (((visits_ok check _ _ _).mp valid).2 child
        (List.mem_of_getElem? slot)) here state

theorem inherited {root node : Node} {path : List Nat} (found : occurrence root path = some node)
    (pending : Bool := false) : atPath true root path pending = some true := by
  induction path generalizing root pending with
  | nil => simp [atPath,mode]
  | cons i rest ih =>
    cases h : root.children[i]? with
    | none => simp [occurrence,h] at found
    | some child =>
      simp [occurrence,h] at found
      simpa [atPath,mode,h] using ih found false

open SourceCode

structure Checked (cfg : Config) (features : Features) (node : Node) : Prop where
  expression : validExpressionNode true cfg.moduleGoal features.callTargets node = true
  primary : ExpressionErrors.checkPrimary true cfg.moduleGoal false node = .ok ()
  statement : validStatementNode {cfg with strict := true}
    features.callTargets features.catchVariables node = .ok ()

theorem entry_strict (entry : Entry) (features : Features) (tree : Node) :
    (entry.origin.initial tree || (entry.config features).moduleGoal || hasUseStrictDirective tree) =
      entry.origin.initial tree := by
  cases entry with
  | script => simp [Entry.origin,StrictOrigin.initial,Entry.config,Entry.goal]
  | module => rfl
  | eval context =>
    cases context with
    | none => simp [Entry.origin,StrictOrigin.initial,Entry.config,Entry.goal]
    | some ctx => cases h : ctx.callerStrict <;>
        simp [Entry.origin,StrictOrigin.initial,Entry.config,Entry.goal,h]

private theorem checked_tree {cfg : Config} {features : Features} {tree node : Node}
    {path : List Nat} (ready : fullyRefined tree = true)
    (treeOk : checkTreeMode cfg features tree false = .ok ())
    (found : occurrence tree path = some node)
    (query : atPath (cfg.strict || cfg.moduleGoal || hasUseStrictDirective tree) tree path =
      some true) : Checked cfg features node := by
  have stable := Supplemental.normalize_complete ready
  unfold checkTreeMode at treeOk
  simp only [stable,ready,ite_true] at treeOk
  rw [sequence_ok,sequence_ok] at treeOk
  have expressions := treeOk.1
  have statements := treeOk.2.1
  unfold ExpressionErrors.check at expressions
  unfold validStatements at statements
  simp only [stable,ready,ite_true] at expressions statements
  have localExpr := checked_at expressions found query
  have localStmt := checked_at statements found query
  rw [sequence_ok] at localStmt
  split at localExpr
  · exact ⟨by assumption,localExpr,localStmt.1⟩
  · contradiction

/-- An accepted Script, Module, direct eval or indirect eval satisfies
both strict expression and strict statement checks at each strict
occurrence. The occurrence may lie in nested code or a lexical subtree. -/
theorem accepted_at {entry : Entry} {features : Features} {source : Source}
    {tree node : Node} {path : List Nat} (accepted : Accepted entry features source tree)
    (found : occurrence tree path = some node)
    (query : isStrict entry.origin tree path = some true) :
    Checked (entry.config features) features node := by
  have passes := accepted.errors
  unfold check checkMode at passes
  rw [sequence_ok] at passes
  have localChecks := checked_tree accepted.parsed.complete passes.1 found
  simp only [entry_strict] at localChecks
  have checked := localChecks query
  exact ⟨checked.expression,checked.primary,checked.statement⟩

/-- A directive on the complete function expression puts the parameter
subtree in strict mode in the third ParseText. Its own fragment parse
does not see that directive. -/
structure ParameterSite (params body expr : Node) : Prop where
  child : params ∈ expr.children
  strict : hasUseStrictDirective body = true → entersStrictFunction expr params = true

theorem strict_child {check : Bool → Node → Except ε Unit} {a : Bool} {n p : Node}
    (ok : forEachWithMode a n check = .ok ())
    (child : p ∈ n.children) (forced : entersStrictFunction n p = true) :
    forEachWithMode true p check = .ok () := by
  have here := ((visits_ok check n a false).mp ok).2 p child
  simp only [childStrict,forced,Bool.true_or,Bool.or_true] at here
  apply (visits_ok check p true false).mpr
  simpa [mode] using (visits_ok check p true _).mp here

theorem parameterCheck {kind : DynamicKind} {parameters : List JSString} {text : JSString}
    {source : DynamicSource kind parameters text} {features : Features}
    {params body expr : Node} (accepted : DynamicAccepted features source params body expr)
    (site : ParameterSite params body expr) :
    checkTree (dynamicConfig features body) features params = .ok () := by
  cases dir : hasUseStrictDirective body with
  | false =>
    have eq : dynamicConfig features body = dynamicParseConfig features := by
      simp [dynamicConfig,dynamicParseConfig,dir]
    rw [eq]
    exact (sequence_ok _ _ |>.mp accepted.standaloneParametersValid).1
  | true =>
    have ok := accepted.expressionValid
    have a := accepted.expressionParse.complete
    have b := accepted.parameterParse.complete
    unfold checkTree checkTreeMode at ok ⊢
    simp only [Supplemental.normalize_complete a,Supplemental.normalize_complete b,
      a,b,ite_true,sequence_ok,ExpressionErrors.check,validStatements] at ok ⊢
    unfold dynamicConfig
    rw [dir]
    refine ⟨?_,?_,?_⟩
    · exact strict_child ok.1 site.child (site.strict dir)
    · exact strict_child ok.2.1 site.child (site.strict dir)
    · exact strict_child ok.2.2 site.child (site.strict dir)

/-- Both stored fragments are strict whenever a generated function's
body contains its own directive. This covers all four constructor kinds. -/
theorem dynamic_at {kind : DynamicKind} {parameters : List JSString} {text : JSString}
    {source : DynamicSource kind parameters text} {features : Features}
    {params body expr fragment node : Node} {path : List Nat}
    (accepted : DynamicAccepted features source params body expr)
    (site : ParameterSite params body expr)
    (directive : hasUseStrictDirective body = true)
    (whereIn : fragment = params ∨ fragment = body)
    (found : occurrence fragment path = some node) :
    Checked (dynamicConfig features body) features node := by
  have state : atPath ((dynamicConfig features body).strict ||
      (dynamicConfig features body).moduleGoal || hasUseStrictDirective fragment)
      fragment path = some true := by
    simpa [dynamicConfig,directive] using inherited found false
  rcases whereIn with rfl|rfl
  · exact checked_tree accepted.parameterParse.complete (parameterCheck accepted site) found state
  · exact checked_tree accepted.bodyParse.complete accepted.bodyValid found state

/-- Once a strict context is entered, the mode of every deeper occurrence
is strict, including function parameters with their own subexpressions. -/
theorem strict_descendant {root parent child : Node} {path suffix : List Nat} {origin : StrictOrigin}
    (found : occurrence root path = some parent) (below : occurrence parent suffix = some child)
    (strict : isStrict origin root path = some true) :
    isStrict origin root (path ++ suffix) = some true := by
  suffices go : ∀ tree path a b, occurrence tree path = some parent →
      atPath a tree path b = some true → atPath a tree (path ++ suffix) b = some true from
    go root path _ false found strict
  intro tree indices
  induction indices generalizing tree with
  | nil =>
    intro a b here state
    cases here
    cases suffix with
    | nil => exact state
    | cons i rest =>
      cases h : parent.children[i]? with
      | none => simp [occurrence,h] at below
      | some sub =>
        simp [occurrence,h] at below
        have modeOn : mode a parent = true := Option.some.inj state
        simpa [atPath,modeOn,h] using inherited below false
  | cons i rest ih =>
    intro a b here state
    cases h : tree.children[i]? with
    | none => simp [occurrence,h] at here
    | some sub =>
      simp only [atPath,occurrence,List.cons_append,h] at here state ⊢
      exact ih sub _ _ here state

theorem atPath_of_occurrence {n : Node} {path : List Nat} {node : Node}
    (found : occurrence n path = some node) (outer pending : Bool) :
    ∃ strict, StrictMode.atPath outer n path pending = some strict := by
  induction path generalizing n outer pending with
  | nil => exact ⟨_,rfl⟩
  | cons i path ih =>
    cases slot : n.children[i]? with
    | none => simp [occurrence,slot] at found
    | some child =>
      simp only [StrictMode.atPath,slot]
      simp [occurrence,slot] at found
      exact ih found _ _

end Ecma262.Runtime.AnnexC
