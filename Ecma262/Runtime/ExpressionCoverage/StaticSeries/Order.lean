module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Declarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries
open Grammar ScriptSyntax LoopAudit
open Classes (strict)
open Classes.StaticBlocks (Closed sub row)
open Objects (Gives)
open StatementAudit (Matches)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {x y : Node} {ts us : Stream}
    {ρ σ : Env} {xs : List Node} {path : List Nat}
    {a : ScriptBody} {as : List ScriptBody}

inductive Item (ctx : Context) (x : Node) (path : List Nat) : ScriptBody → Prop
  | simple (leaf : Classes.StaticBlocks.Item ctx x path effect) : Item ctx x path (StatementAudit.plain effect)
  | declaration {a : ScriptBody} (shape : ∃ ts ρ xs, x = .production .StatementListItem ts ρ xs) (decl : Declaration ctx x path false a) : Item ctx x path a

theorem Item.labels (h : Item ctx x path a) : Closed x := by
  cases h with
  | simple leaf => exact leaf.labels
  | declaration _ decl => exact decl.labels

theorem Item.compiled (h : Item ctx x path a) : Gives ctx path x (.body a) := by
  cases h with
  | simple leaf => exact leaf.compiled
  | declaration _ decl => exact decl.compiled

theorem Item.names (h : Item ctx x path a) : Matches x [a] := by
  cases h with
  | simple leaf =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,effect⟩ := leaf.leaf
    cases effect <;> exact ⟨.same {},rfl,rfl,rfl⟩
  | declaration _ decl => exact decl.names

theorem Item.shape (h : Item ctx x path a) : ∃ ts ρ xs, x = .production .StatementListItem ts ρ xs := by
  cases h with
  | simple leaf =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := leaf.leaf
    exact ⟨_,_,_,rfl⟩
  | declaration shape _ => exact shape

theorem item_compiled (p : Input (strict ctx) .StatementListItem x) (test : item x = true)
    (h : Ready (strict ctx) x) (path : List Nat) : ∃ a, Item (strict ctx) x path a := by
  rcases Bool.or_eq_true_iff.mp test with old|added
  · obtain ⟨_,proof⟩ := Classes.StaticBlocks.item_compiled p old (Classes.StaticBlocks.ready h.smaller) path
    exact ⟨_,.simple proof⟩
  · obtain ⟨_,proof⟩ := declarations h.toSupply ⟨[],rfl⟩ p.valid h.lexical added path false
    exact ⟨_,.declaration p.shape proof⟩

inductive Order (ctx : Context) : Node → List Nat → List ScriptBody → Prop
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
    simp only [pieces,Bool.false_and,Bool.and_false,Bool.false_and,show (NT.StatementList == .IfStatement) = false from rfl,
      Bool.false_eq_true,ite_false]
    exact done
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces ctx.realm ctx.opts .StatementList xs path ctx.cfg false
    rw [children]
  cases shape <;> rfl

open DeclarationAudit (children_cons children_nil)

theorem Order.compiled (h : Order ctx x path as) :
    Gives ctx path x (.items as) := by
  induction h with
  | first one =>
    exact list_out (ctx := ctx) .first (children_cons one.compiled children_nil)
  | more _ one ih =>
    exact list_out (ctx := ctx) .more (children_cons ih (children_cons one.compiled children_nil))

theorem Order.shape (h : Order ctx x path as) : ∃ ts ρ xs, x = .production .StatementList ts ρ xs := by
  cases h <;> exact ⟨_,_,_,rfl⟩

open Declarations
open StatementAudit (names_append)

theorem Order.names (h : Order ctx x path as) : Matches x as := by
  induction h with
  | first one =>
    obtain ⟨_,_,_,rfl⟩ := one.shape
    exact one.names
  | more prior one ih =>
    obtain ⟨_,_,_,rfl⟩ := prior.shape
    obtain ⟨_,_,_,rfl⟩ := one.shape
    obtain ⟨l,el,ll,vl⟩ := ih
    obtain ⟨d,ed,ld,vd⟩ := one.names
    refine ⟨l.append d,?_,?_,?_⟩
    · change (do return (← scopes _).append (← scopes _) : Declarations.Result) = _
      rw [el,ed]; rfl
    · simpa only [Scopes.append,Scope.append,StatementAudit.lexical,List.flatMap_append,
        List.map_append] using names_append ll ld
    · simpa only [Scopes.append,Scope.append,StatementAudit.variables,List.flatMap_append]
        using names_append vl vd

end Ecma262.Runtime.ExpressionCoverage.StaticSeries
