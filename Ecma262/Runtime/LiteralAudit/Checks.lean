module

public import Ecma262.Runtime.LiteralAudit.Translation
public import Ecma262.Runtime.ExpressionSource

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar ScriptSyntax JSONScript StrictMode
open SourceTranslation (layers)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {nt k : NT} {t : Token} {x n : Node} {c : Config} {ts : Grammar.Stream} {ρ : Env}

abbrev Check := Bool → Node → ModuleResult Unit

def visit (check : Check) (node : Node) (below : List (Bool → Bool → ModuleResult Unit))
    (outer pending : Bool) : ModuleResult Unit := do
  let strict := mode outer node
  check strict node
  for (child, walk) in node.children.zip below do
    walk (strict || childStrict pending node child)
      (if strict then false else pendingArrow node child)

theorem visit_one (check : Check) (strict : Bool) (one : n.children = [x])
    (own : mode strict n = strict) (sub : childStrict false n x = false)
    (clear : pendingArrow n x = false) :
    forEachWithMode strict n check =
      (do check strict n; forEachWithMode strict x check : ModuleResult Unit) := by
  change n.fold (visit check) strict false = (do check strict n; x.fold (visit check) strict false)
  have shape : n.fold (visit check) = visit check n (n.children.map (Node.fold (visit check))) := by
    cases n <;> simp only [Node.fold,Node.children,Supplemental.fold_children,List.map_nil]
  rw [shape,one,List.map_cons,List.map_nil]
  generalize x.fold (visit check) = w
  unfold visit
  simp only [own,one,List.zip_cons_cons,List.forIn_cons,sub,clear,Bool.or_false,ite_self]
  cases check strict n with
  | error => rfl
  | ok u =>
    cases u
    cases w strict false with
    | error => rfl
    | ok a => cases a;rfl

def Local (check : Check) : Prop :=
  (∀ strict span, check strict (.terminal span) = .ok ()) ∧
  (∀ strict k, lexicalNT k → ∀ span env children, check strict (.production k span env children) = .ok ()) ∧
  (∀ strict k, k ∈ layers → ∀ span env child, check strict (.production k span env [child]) = .ok ())

theorem lexical_walk (ok : Local check) (p : LexicalTree x) (strict : Bool) :
    forEachWithMode strict x check = .ok () := by
  apply Traversal.walk p
  · intro y lex z member
    cases lex with
    | terminal => contradiction
    | production _ sub => exact sub z member
  · intro y lex outer
    cases lex with
    | terminal => exact ok.1 _ _
    | production k => exact ok.2.1 _ _ k _ _ _

private theorem plain_layer (kind : k ∈ layers)
    (strict : Bool) (n : Node) (span : Grammar.Stream) (env : Env) :
    let a := Node.production k span env [n]
    mode strict a = strict ∧ childStrict false a n = false ∧ pendingArrow a n = false := by
  simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
  repeat' first | exact ⟨by cases strict <;> rfl,by unfold childStrict entersStrictFunction; cases n.symbol <;> rfl,rfl⟩ |
    rcases kind with rfl|kind

theorem Spine.walk (member : nt ∈ kinds) (s : Spine nt t x n)
    (tree : LexicalTree x) (ok : Local check) (strict : Bool) :
    forEachWithMode strict n check = check strict (.token nt t [x]) := by
  induction s with
  | atom =>
    have plain : mode strict (.token nt t [x]) = strict ∧
        childStrict false (.token nt t [x]) x = false ∧ pendingArrow (.token nt t [x]) x = false := by
      simp [kinds] at member
      rcases member with rfl|rfl|rfl|rfl <;>
        exact ⟨by cases strict <;> rfl,by unfold childStrict entersStrictFunction; cases x.symbol <;> rfl,rfl⟩
    rw [visit_one _ _ (x := x) rfl plain.1 plain.2.1 plain.2.2,lexical_walk ok tree]
    cases check strict (.token nt t [x]) with
    | error => rfl
    | ok u => cases u;rfl
  | @layer k child span env kind _ ih =>
    obtain ⟨own,sub,pending⟩ := plain_layer kind strict child span env
    rw [visit_one _ _ (x := child) rfl own sub pending,ok.2.2 _ _ kind,ih]
    rfl

def expressionCheck (moduleGoal web json : Bool) : Check := fun strict node => do
  unless validExpressionNode strict moduleGoal web node do throw .syntaxError
  ExpressionErrors.checkPrimary strict moduleGoal json node

def statementCheck (cfg : Config) (web legacyCatch : Bool) : Check := fun strict node => do
  let localCfg := {cfg with strict}
  validStatementNode localCfg web legacyCatch node
  match node.symbol with
  | some .IfStatement => StatementErrors.syntheticBlocks node
  | some .ScriptBody | some .ModuleBody | some .FunctionBody | some .ClassStaticBlockBody =>
    unless validLabelsFor localCfg node do
      if StatementErrors.oversizedLabel node then throw .stringLimit
      else throw .syntaxError
  | _ => pure ()

def functionCheck (cfg : Config) : Check := fun strict node => do
  match node.symbol with
  | some .FunctionBody => SourceCode.checkScope node
  | some .ClassTail => unless validClassTail node do throw .syntaxError
  | _ => SourceCode.checkFunction {cfg with strict} node

theorem expression_local (moduleGoal web json : Bool) : Local (expressionCheck moduleGoal web json) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro strict k lex span env children
    cases k <;> first | rfl | contradiction
  intro strict k kind span env child
  simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
  repeat' first | rfl | rcases kind with rfl|kind
  all_goals cases child <;> rfl

theorem statement_local (cfg : Config) (web legacyCatch : Bool) :
    Local (statementCheck cfg web legacyCatch) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro strict k lex span env children
    cases k <;> first | rfl | contradiction
  intro strict k kind span env child
  simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
  repeat' first | rfl | rcases kind with rfl|kind

theorem function_local (cfg : Config) : Local (functionCheck cfg) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro strict k lex span env children
    cases k <;> first | rfl | contradiction
  intro strict k kind span env child
  simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
  repeat' first | rfl | rcases kind with rfl|kind

theorem Spine.no_directive (s : Spine nt t x n) : hasUseStrictDirective n = false := by
  cases s with
  | atom => rfl
  | layer kind =>
    simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at kind
    repeat' first | rfl | rcases kind with rfl|kind

namespace Description

theorem expressions (d : Description c n) (cfg : Config) (web json : Bool) :
    ExpressionErrors.check cfg web json n =
      if d.forbidden (cfg.strict || cfg.moduleGoal) then .error .syntaxError else .ok () := by
  obtain ⟨stable,ready⟩ := d.spine.ready d.member (complete d.member d.parse)
  unfold ExpressionErrors.check
  simp only [stable,ready,ite_true,d.spine.no_directive,Bool.or_false]
  change forEachWithMode _ n (expressionCheck cfg.moduleGoal web json) = _
  rw [d.spine.walk d.member (lexical_tree d.member d.parse) (expression_local ..)]
  exact lexical_check d.member _ _ _

theorem statements (d : Description c n) (cfg : Config) (web legacyCatch : Bool) :
    validStatements cfg web legacyCatch n = .ok () := by
  obtain ⟨stable,ready⟩ := d.spine.ready d.member (complete d.member d.parse)
  unfold validStatements
  simp only [stable,ready,ite_true]
  change forEachWithMode _ n (statementCheck cfg web legacyCatch) = _
  rw [d.spine.walk d.member (lexical_tree d.member d.parse) (statement_local ..)]
  have m := d.member
  generalize root d.parse = y
  generalize d.nt = k at m ⊢
  simp [kinds] at m
  rcases m with rfl|rfl|rfl|rfl <;> rfl

/-- The complete source checks reject precisely the strict-mode
alternatives. Oversized but well-formed strings pass syntax checks. -/
theorem checkTree (d : Description c n) (cfg : Config) (features : SourceCode.Features)
    (json : Bool) :
    SourceCode.checkTreeMode cfg features n json =
      if d.forbidden (cfg.strict || cfg.moduleGoal) then .error .syntaxError else .ok () := by
  obtain ⟨stable,ready⟩ := d.spine.ready d.member (complete d.member d.parse)
  have functions : forEachWithMode cfg.strict n (functionCheck cfg) = .ok () := by
    rw [d.spine.walk d.member (lexical_tree d.member d.parse) (function_local cfg)]
    have m := d.member
    generalize root d.parse = y
    generalize d.nt = k at m ⊢
    simp [kinds] at m
    rcases m with rfl|rfl|rfl|rfl <;> rfl
  unfold SourceCode.checkTreeMode
  simp only [stable,ready,ite_true,d.expressions,d.statements]
  split
  · rfl
  exact functions

theorem translate (d : Description c n) (r : Realm) (opts : Options)
    (cfg : Config) (path : List Nat) :
    translateExpression r opts cfg n path =
      issue (d.forbidden (cfg.strict || cfg.moduleGoal)) (d.eval r) := by
  simp only [translateExpression,SourceCode.checkTree,d.checkTree,d.body]
  rw [show (cfg.strict || cfg.moduleGoal || cfg.moduleGoal) =
    (cfg.strict || cfg.moduleGoal) by simp]
  cases d.forbidden (cfg.strict || cfg.moduleGoal)
  · exact congrArg Except.ok (d.code_eval r)
  · rfl

end Description
end Ecma262.Runtime.LiteralAudit
