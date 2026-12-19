module

public import Ecma262.Grammar.StatementEarlyAuditBlocks
public import Ecma262.Grammar.StatementEarlyAuditLabels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.StatementEarlyAudit
open StrictMode SourceCode StatementErrors
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- A site with its inherited strict mode, including the pending bit
maintained through the refined AsyncArrowHead. Sibling occurrences of
the same subtree may have different modes. -/
inductive Site : Bool → Bool → Node → Bool → Node → Prop
  | here : Site outer pending n (mode outer n) n
  | descend (member : child ∈ n.children)
      (deeper : Site (mode outer n || childStrict pending n child)
        (if mode outer n then false else pendingArrow n child) child strict sub) :
      Site outer pending n strict sub

theorem sequence (x y : ModuleResult Unit) :
    (do x; y : ModuleResult Unit) = .ok () ↔ x = .ok () ∧ y = .ok () := by
  cases x with
  | error e => exact iff_of_false (fun h => nomatch h) (fun h => nomatch h.1)
  | ok => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

private def inspect (test : Bool → Node → ModuleResult Unit)
    (n : Node) (below : List (Bool → Bool → ModuleResult Unit)) (outer pending : Bool) :
    ModuleResult Unit := do
  let current := mode outer n
  test current n
  for (child, walk) in n.children.zip below do
    walk (current || childStrict pending n child)
      (if current then false else pendingArrow n child)

private theorem all_children (test : Bool → Node → ModuleResult Unit)
    (n : Node) (current pending : Bool) (xs : List Node) :
    (do
      for (child,walk) in xs.zip (xs.map (Node.fold (inspect test))) do
        walk (current || childStrict pending n child)
          (if current then false else pendingArrow n child) : ModuleResult Unit) = .ok () ↔
      ∀ x ∈ xs, x.fold (inspect test) (current || childStrict pending n x)
        (if current then false else pendingArrow n x) = .ok () := by
  induction xs with
  | nil => simp; rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons,List.forall_mem_cons]
    cases x.fold (inspect test) (current || childStrict pending n x)
        (if current then false else pendingArrow n x) with
    | ok => exact ⟨fun h => ⟨rfl,ih.mp h⟩,fun h => ih.mpr h.2⟩
    | error => exact iff_of_false (fun h => nomatch h) (fun h => nomatch h.1)

theorem all_sites (test : Bool → Node → ModuleResult Unit) (n : Node) (outer : Bool) :
    forEachWithMode outer n test = .ok () ↔
      ∀ strict sub, Site outer false n strict sub → test strict sub = .ok () := by
  suffices ∀ a b, n.fold (inspect test) a b = .ok () ↔
      ∀ strict sub, Site a b n strict sub → test strict sub = .ok () from this outer false
  induction n using Supplemental.childrenInduction with
  | step n ih =>
    intro a b
    have shape : n.fold (inspect test) = inspect test n (n.children.map (Node.fold (inspect test))) := by
      cases n <;> simp only [Node.fold,Node.children,Supplemental.fold_children,List.map_nil]
    rw [shape]
    change (do test (mode a n) n; _ : ModuleResult Unit) = .ok () ↔ _
    rw [sequence,all_children]
    constructor
    · rintro ⟨self,children⟩ strict sub position
      cases position with
      | here => exact self
      | descend mem rest => exact (ih _ mem _ _).mp (children _ mem) _ _ rest
    · intro ok
      exact ⟨ok _ _ .here,fun _ mem =>
        (ih _ mem _ _).mpr (fun _ _ rest => ok _ _ (.descend mem rest))⟩

def boundary : Option NT → Bool
  | some .ScriptBody | some .ModuleBody | some .FunctionBody | some .ClassStaticBlockBody => true
  | _ => false

def localTest (cfg : Config) (web legacy : Bool) (strict : Bool) (n : Node) :
    ModuleResult Unit := do
  let localCfg := {cfg with strict}
  validStatementNode localCfg web legacy n
  match n.symbol with
  | some .IfStatement => syntheticBlocks n
  | some .ScriptBody | some .ModuleBody | some .FunctionBody | some .ClassStaticBlockBody =>
    unless validLabelsFor localCfg n do
      if oversizedLabel n then throw .stringLimit
      else throw .syntaxError
  | _ => pure ()

def Local (cfg : Config) (web legacy : Bool) (n : Node) : Prop :=
  validStatementNode cfg web legacy n = .ok () ∧
  (n.symbol = some .IfStatement → ∀ child ∈ n.children,
    child.symbol = some .FunctionDeclaration → ∃ name, boundNames child = .ok [name]) ∧
  (boundary n.symbol = true →
    (∀ q, closed q n) ∧ Labels.inspect (.syntax cfg) n {} = false)

theorem local_iff (cfg : Config) (web legacy strict : Bool) (n : Node) :
    localTest cfg web legacy strict n = .ok () ↔ Local {cfg with strict} web legacy n := by
  unfold localTest Local
  rw [← syntheticBlocks_names,← valid_labels,sequence]
  apply and_congr_right
  intro _
  generalize n.symbol = tag
  have labels (cfg : Config) :
      (do unless validLabelsFor cfg n do
        if oversizedLabel n then throw .stringLimit
        else throw .syntaxError : ModuleResult Unit) = .ok () ↔
      validLabels n = true ∧ Labels.inspect (.syntax cfg) n {} = false := by
    rw [← Bool.not_eq_true',← Bool.and_eq_true]
    change _ ↔ validLabelsFor cfg n = true
    cases validLabelsFor cfg n <;> cases oversizedLabel n <;>
      first | exact iff_of_true rfl rfl | exact iff_of_false (fun h => nomatch h) (fun h => nomatch h)
  cases tag with
  | none => simp [boundary]; rfl
  | some k =>
    cases k <;> simp only [boundary,Option.some.injEq,reduceCtorEq,false_implies,true_implies,
      true_and,and_true,Bool.false_eq_true,iff_true] <;> first | rfl | exact labels _

def inherited (cfg : Config) (tree : Node) := cfg.strict || cfg.moduleGoal || hasUseStrictDirective tree

theorem valid_statements {tree : Node} (complete : fullyRefined tree = true)
    (cfg : Config) (web legacy : Bool) :
    validStatements cfg web legacy tree = .ok () ↔
    ∀ strict n, Site (inherited cfg tree) false tree strict n →
      Local {cfg with strict} web legacy n := by
  unfold validStatements
  simp only [Supplemental.normalize_complete complete,complete,ite_true]
  rw [← show (∀ strict n, Site (inherited cfg tree) false tree strict n →
      localTest cfg web legacy strict n = .ok ()) ↔ _ from
    forall_congr' (fun s => forall_congr' fun n => forall_congr' fun _ => local_iff cfg web legacy s n)]
  exact all_sites (localTest cfg web legacy) _ _

end Ecma262.Grammar.StatementEarlyAudit
