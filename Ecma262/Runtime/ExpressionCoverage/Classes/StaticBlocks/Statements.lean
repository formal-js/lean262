module

public import Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
open Grammar ScriptSyntax LoopAudit
open StatementAudit (Action compile_wrapper)
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x y root : Node} {ts us : Stream}
    {ρ σ : Env} {xs : List Node} {path : List Nat}
    {a : IR.Stmt} {as : List IR.Stmt}

def Closed (x : Node) : Prop := ∀ check labels, Labels.inspect check x labels = false

/-- The four leaf kinds have no local labels. Every expression in
either of the expression-bearing forms is evaluated outside tail position. -/
def Ready (ctx : Context) (root : Node) :=
  ∀ x, Below root x → Input ctx .Expression x → Typed ctx x

theorem Ready.below (ready : Ready ctx root) (pos : Within root x) : Ready ctx x :=
  fun _ site => ready _ (pos.below site)

theorem ready (ih : Smaller ctx root) : Ready ctx root :=
  fun x pos => (ih x pos).typed (by decide) (by decide)

theorem action (p : Input (strict ctx) k (.production k ts ρ xs))
    (kind : k ∈ StatementAudit.simpleKinds)
    (h : Ready (strict ctx) (.production k ts ρ xs)) (path : List Nat) :
    ∃ a, Action ctx.realm ctx.opts (strict ctx).cfg path k xs a := by
  cases leaf p kind with
  | empty => exact ⟨_,.empty⟩
  | debugger => exact ⟨_,.debugger⟩
  | expression =>
    have childInput := sub p (by decide) (.head _)
    obtain ⟨_,done,_⟩ := h _ (child (.head _)) childInput (0::path) false
    exact ⟨_,.expr done⟩
  | thrown =>
    have childInput := sub p (by decide) (.tail _ (.head _))
    obtain ⟨_,done,_⟩ := h _ (child (.tail _ (.head _))) childInput (1::path) false
    exact ⟨_,.thrown done⟩

structure Item (ctx : Context) (x : Node) (path : List Nat) (a : IR.Stmt) : Prop where
  leaf : ∃ k ts ρ xs us σ vs τ, x =
      .production .StatementListItem vs τ [.production .Statement us σ [.production k ts ρ xs]] ∧
    Action ctx.realm ctx.opts ctx.cfg (0::0::path) k xs a
  labels : Closed x
  compiled : Gives ctx path x (.body (StatementAudit.plain a))

theorem item_compiled (p : Input (strict ctx) .StatementListItem x) (test : item x = true)
    (h : Ready (strict ctx) x) (path : List Nat) : ∃ a, Item (strict ctx) x path a := by
  unfold item at test
  split at test
  · have stmt := sub p (by decide) (.head _)
    have inner := sub stmt (by decide) (.head _)
    have kind := List.contains_iff_mem.mp test
    obtain ⟨a,proof⟩ := action inner kind
      ((h.below (child (.head _)).position).below (child (.head _)).position) (0::0::path)
    refine ⟨a,⟨_,_,_,_,_,_,_,_,rfl,proof⟩,?_,?_⟩
    · intro check labels
      cases proof <;> rfl
    · unfold Gives
      rw [compile_wrapper (nt := .StatementListItem) (by decide),
        compile_wrapper (nt := .Statement) (by decide)]
      exact proof.compiled
  · contradiction

inductive Order (ctx : Context) : Node → List Nat → List IR.Stmt → Prop
  | first {ts ρ path last a} (one : Item ctx last (0::path) a) :
      Order ctx (.production .StatementList ts ρ [last]) path [a]
  | more {ts ρ path prior last a as} (previous : Order ctx prior (0::path) as) (one : Item ctx last (1::path) a) :
      Order ctx (.production .StatementList ts ρ [prior,last]) path (as ++ [a])

theorem order {ts : Stream} {ρ : Env} {xs : List Node} (p : Input (strict ctx) .StatementList (.production .StatementList ts ρ xs))
    (test : statements (.production .StatementList ts ρ xs) = true)
    (h : Ready (strict ctx) (.production .StatementList ts ρ xs)) (path : List Nat) :
    ∃ as, Order (strict ctx) (.production .StatementList ts ρ xs) path as := by
  obtain ⟨r,mem,fit⟩ := row p (by decide)
  change r ∈ [_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · cases fit with | call one z =>
    cases z
    rw [statements] at test
    obtain ⟨_,good⟩ := item_compiled (sub p (by decide) (.head _)) test
      (h.below (child (.head _)).position) (0::path)
    exact ⟨_,.first good⟩
  · cases fit with | call earlier more =>
    cases more with | call one z =>
    cases z
    rw [statements,Bool.and_eq_true_iff] at test
    obtain ⟨_,previous⟩ := order (sub p (by decide) (.head _)) test.1
      (h.below (child (.head _)).position) (0::path)
    obtain ⟨_,good⟩ := item_compiled (sub p (by decide) (.tail _ (.head _))) test.2
      (h.below (child (.tail _ (.head _))).position) (1::path)
    exact ⟨_,.more previous good⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem Order.labels (h : Order ctx x path as) : Closed x := by
  induction h with
  | first one =>
    intro check labels
    change (Labels.inspect check _ labels || false) = false
    rw [one.labels check labels]
    rfl
  | more _ one ih =>
    intro check labels
    let next := Labels.clearPending check labels
    change (Labels.inspect check _ next || (Labels.inspect check _ next || false)) = false
    rw [ih check next,one.labels check next]
    rfl

private inductive ListOutput : List Piece → List ScriptBody → Prop
  | first : ListOutput [.body b] [b]
  | more : ListOutput [.items bs,.body b] (bs ++ [b])

private theorem list_out {ps : List Piece} {bs : List ScriptBody} (shape : ListOutput ps bs)
    (done : DeclarationAudit.childrenAt ctx.realm ctx.opts ctx.cfg path 0 xs = .ok ps) :
    compile ctx.realm ctx.opts (.production .StatementList ts ρ xs) path ctx.cfg false =
      .ok (.items bs) := by
  have children : pieces ctx.realm ctx.opts .StatementList xs path ctx.cfg false = .ok ps := by
    simp only [pieces,Bool.false_and,Bool.and_false,show (NT.StatementList == .IfStatement) = false from rfl,
      Bool.false_eq_true,ite_false]
    exact done
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts .StatementList xs path ctx.cfg false
    rw [children]
  cases shape <;> rfl

open DeclarationAudit (children_cons children_nil)

theorem Order.compiled (h : Order ctx x path as) :
    Gives ctx path x (.items (as.map StatementAudit.plain)) := by
  induction h with
  | first one =>
    exact list_out (ctx := ctx) .first (children_cons one.compiled children_nil)
  | more _ one ih =>
    rw [List.map_append]
    exact list_out (ctx := ctx) .more (children_cons ih (children_cons one.compiled children_nil))

end Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
