module

public import Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks.Statements

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
open Grammar ScriptSyntax LoopAudit
open DeclarationAudit (childrenAt children_cons children_nil terminal)
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {x code : Node} {path : List Nat} {ts us : Stream}
    {ρ σ : Env} {xs : List Node} {k : NT} {ps : List Piece} {program : ScriptBody}

theorem assemble (kind : k ∈ [NT.ClassStaticBlock,.ClassStaticBlockBody,.ClassStaticBlockStatementList])
    (check : ClassAudit.Checked ctx.cfg k (.production k ts ρ xs))
    (ok : childrenAt ctx.realm ctx.opts ctx.cfg path 0 xs = .ok ps) :
    classPiece ctx.realm ctx.cfg (.production k ts ρ xs) path k ps = .ok result →
      Gives ctx path (.production k ts ρ xs) result := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl
  all_goals
    unfold Gives
    rw [ClassAudit.compile_at _ (by decide) (by decide) check]
    · exact id
    · simp only [pieces,Bool.false_and,Bool.and_false,show (NT.ClassStaticBlock == NT.IfStatement) = false from rfl,
        show (NT.ClassStaticBlockBody == NT.IfStatement) = false from rfl,
        show (NT.ClassStaticBlockStatementList == NT.IfStatement) = false from rfl,
        Bool.false_eq_true,ite_false]
      exact ok

def empty : ScriptBody := {code := .done (.normal (some .undefined))}

inductive Contents (ctx : Context) : List Node → List Nat → ScriptBody → Prop
  | nil {path : List Nat} : Contents ctx [] path empty
  | some {path : List Nat} {list : Node} {as : List IR.Stmt} (order : Order ctx list (0::path) as) :
      Contents ctx [list] path (ScriptBody.list (as.map StatementAudit.plain))

theorem Contents.compiled (h : Contents ctx xs path program) :
    Gives ctx path (.production .ClassStaticBlockStatementList ts ρ xs) (.body program) := by
  cases h with
  | nil => rfl
  | some order =>
    exact assemble (ctx := ctx) (k := .ClassStaticBlockStatementList) (by decide) trivial
      (children_cons order.compiled children_nil) rfl

theorem Contents.labels (h : Contents ctx xs path program) :
    Closed (.production .ClassStaticBlockBody ts ρ [.production .ClassStaticBlockStatementList us σ xs]) := by
  intro check labels
  cases h with
  | nil => rfl
  | some order =>
    change ((Labels.inspect check _ labels || false) || false) = false
    rw [order.labels check labels]
    rfl

theorem Closed.valid (h : Closed x) (cfg : Config) : validLabelsFor cfg x = true := by
  unfold Closed at h
  simp [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,h]

def listTest : List Node → Bool
  | [] => true
  | [list] => statements list
  | _ => false

theorem contents (p : Input (strict ctx) .ClassStaticBlockStatementList
    (.production .ClassStaticBlockStatementList ts ρ xs))
    (test : listTest xs = true) (h : Ready (strict ctx) (.production .ClassStaticBlockStatementList ts ρ xs))
    (path : List Nat) : ∃ program, Contents (strict ctx) xs path program := by
  obtain ⟨r,mem,fit⟩ := row p (by decide)
  change r ∈ [_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · cases fit
    exact ⟨_,.nil⟩
  · cases fit with | call _ z =>
    cases z
    obtain ⟨_,proof⟩ := order (sub p (by decide) (.head _)) test
      (h.below (child (.head _)).position) (0::path)
    exact ⟨_,.some proof⟩

structure Body (ctx : Context) (code : Node) (path : List Nat) (program : ScriptBody) : Prop where
  input : Input ctx .ClassStaticBlockBody code
  source : ∃ ts ρ us σ xs, code =
    .production .ClassStaticBlockBody ts ρ [.production .ClassStaticBlockStatementList us σ xs] ∧
    Contents ctx xs (0::path) program
  compiled : Gives ctx path code (.body program)

theorem body (p : Input (strict ctx) .ClassStaticBlockBody (.production .ClassStaticBlockBody ts ρ
    [.production .ClassStaticBlockStatementList us σ xs]))
    (test : listTest xs = true) (h : Ready (strict ctx) (.production .ClassStaticBlockBody ts ρ
      [.production .ClassStaticBlockStatementList us σ xs])) (path : List Nat) :
    ∃ program, Body (strict ctx) (.production .ClassStaticBlockBody ts ρ
      [.production .ClassStaticBlockStatementList us σ xs]) path program := by
  obtain ⟨program,proof⟩ := contents (sub p (by decide) (.head _)) test
    (h.below (child (.head _)).position) (0::path)
  refine ⟨_,p,⟨_,_,_,_,_,rfl,proof⟩,?_⟩
  exact assemble (ctx := strict ctx) (k := .ClassStaticBlockBody) (by decide)
    (proof.labels.valid _) (children_cons proof.compiled children_nil) rfl

structure Block (ctx : Context) (x code : Node) : Prop where
  input : Input ctx .ClassStaticBlock x
  site : x.children[2]? = some code
  keyword : ∃ ts ρ w l r, x = .production .ClassStaticBlock ts ρ
    [.terminal w,.terminal l,code,.terminal r] ∧
    spelling w = [115,116,97,116,105,99] ∧ spelling l = [123] ∧ spelling r = [125]
  bodies : ∀ path, ∃ program, Body ctx code path program
  compiled : ∀ path, Gives ctx path x (.member (.block code path))

theorem block (p : Input (strict ctx) .ClassStaticBlock x)
    (test : simple x = true) (h : Ready (strict ctx) x) : ∃ code, Block (strict ctx) x code := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨r,mem,fit⟩ := row p (by decide)
  change r ∈ [_] at mem
  cases List.mem_singleton.mp mem
  cases fit with | word kw next =>
  cases next with | word l next =>
  cases next with | call _ last =>
  cases last with | word r z =>
  cases z
  have input := sub p (by decide) (.tail _ (.tail _ (.head _)))
  obtain ⟨r,mem,fit⟩ := row input (by decide)
  change r ∈ [_] at mem
  cases List.mem_singleton.mp mem
  cases fit with | call _ last =>
  cases last
  have proof := body input test (h.below (child (.tail _ (.tail _ (.head _)))).position)
  refine ⟨_,p,rfl,⟨_,_,_,_,_,rfl,kw,l,r⟩,proof,?_⟩
  intro path
  obtain ⟨_,built⟩ := proof (2::path)
  exact assemble (ctx := strict ctx) (k := .ClassStaticBlock) (by decide) trivial
    (children_cons terminal (children_cons terminal
      (children_cons built.compiled (children_cons terminal children_nil)))) rfl

end Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
