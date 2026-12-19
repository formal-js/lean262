module

public import Ecma262.Runtime.ExpressionCoverage.Total.Boundary

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open FunctionLists

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k j : NT} {x y root : Node} {ctx : Context}
  {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}
open Nested (Site walk)

theorem smaller {test : Node → Bool} (all : SmallerItems root test) (p : Within root x) :
    SmallerItems x test := fun b => all (p.below b)

theorem descend (site : Site ctx x) (tag : x.symbol ≠ some .StatementListItem)
    (ih : ∀ y ∈ x.children, walk y = true) : walk x = true := by
  rw [Nested.equation,Nested.itemTag,ite_eq_right (fun h => tag (beq_iff_eq.mp h))]
  exact Bool.and_eq_true_iff.mpr ⟨member site,List.all_eq_true.mpr ih⟩

theorem unary (site : Site ctx (.production k ts ρ [x])) (tag : k ≠ .StatementListItem)
    (h : walk x = true) : walk (.production k ts ρ [x]) = true :=
  descend site (fun e => tag (Option.some.inj e)) (by simpa [Node.children] using h)

theorem listWalk {ts : Stream} {ρ : Env} {xs : List Node} (p : Retained c .StatementList (.production .StatementList ts ρ xs))
    (site : Site ctx (.production .StatementList ts ρ xs))
    (safe : Labels.inspect .nesting (.production .StatementList ts ρ xs) {} = false)
    (given : SmallerItems (.production .StatementList ts ρ xs)) :
    walk (.production .StatementList ts ρ xs) = true := by
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.call .StatementListItem [.pass .Yield,.pass .Await,.pass .Return]],
    [.call .StatementList [.pass .Yield,.pass .Await,.pass .Return],
     .call .StatementListItem [.pass .Yield,.pass .Await,.pass .Return]]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call item rest =>
      cases rest
      apply unary site (by decide)
      rw [Nested.equation]; simp only [Nested.itemTag,Node.symbol,beq_self_eq_true,ite_true]
      exact given ((Within.self _).child (.head _)) (Bool.or_eq_false_iff.mp safe).1
  · cases h with
    | call prior rest =>
      cases rest with
      | call item last =>
        cases last
        obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp safe
        apply descend site (by simp [Node.symbol])
        intro y mem
        rcases List.mem_cons.mp mem with rfl|endItem
        · exact listWalk prior (site.down ⟨[0],rfl⟩) a (smaller given ⟨[0],rfl⟩)
        · cases List.mem_singleton.mp endItem
          rw [Nested.equation]; simp only [Nested.itemTag,Node.symbol,beq_self_eq_true,ite_true]
          exact given ((Within.self _).child (.tail _ (.head _))) (Bool.or_eq_false_iff.mp b).1
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem region (site : Site ctx x) (given : SmallerItems x)
    (kind : x.symbol = some .FunctionBody ∨ x.symbol = some .ClassStaticBlockBody) :
    walk x = true := by
  have safe := noJump (site.cert.labels (.self _) kind)
  cases x with
  | terminal => rcases kind with h|h <;> contradiction
  | token =>
    have no := noToken site
    rcases kind with h|h <;> cases Option.some.inj h <;> contradiction
  | production k t e xs =>
    obtain ⟨_,p⟩ := generated site
    rcases kind with h|h <;> cases Option.some.inj h
    · obtain ⟨_,_,_,rfl,w⟩ := oneCall (j := .FunctionStatementList)
        (args := [.pass .Yield,.pass .Await]) p rfl (by decide) rfl
      apply unary site (by decide)
      rcases optionalList (args := [.pass .Yield,.pass .Await,.on .Return]) w rfl (by decide) rfl with
        empty|⟨us,σ,ys,eq,sub⟩
      · cases empty; rfl
      · cases eq
        apply unary (site.down ⟨[0],rfl⟩) (by decide)
        exact listWalk sub (site.down ⟨[0,0],rfl⟩)
          (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp safe).1).1
          (smaller given ⟨[0,0],rfl⟩)
    · obtain ⟨_,_,_,rfl,w⟩ := oneCall (j := .ClassStaticBlockStatementList)
        (args := []) p rfl (by decide) rfl
      apply unary site (by decide)
      rcases optionalList (args := [.off .Yield,.on .Await,.off .Return]) w rfl (by decide) rfl with
        empty|⟨us,σ,ys,eq,sub⟩
      · cases empty; rfl
      · cases eq
        apply unary (site.down ⟨[0],rfl⟩) (by decide)
        exact listWalk sub (site.down ⟨[0,0],rfl⟩)
          (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp safe).1).1
          (smaller given ⟨[0,0],rfl⟩)

end Ecma262.Runtime.ExpressionCoverage.Total
