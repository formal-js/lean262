module

public import Ecma262.Runtime.ExpressionCoverage.Total.Lexical
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ScriptSyntax LoopAudit FunctionLists StatementErrors
open StatementAudit.ForLoops (position)
open Nested (Site)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}
    {x : Node} {l : Labels.Context}

private def permitted : Option Slot → Bool
  | some (.word _) => true
  | some (.call k) => [NT.Expression,.VariableDeclarationList,.LexicalDeclaration,.Statement].contains k
  | none => false

private def bodySlot : Option Slot → Bool
  | some (.call k) => k == .Statement
  | _ => false

private theorem projection (head : Header) (test inc : Bool) :
    let slots := (forSlots head test inc).map some
    slots.all permitted = true ∧ (slots.filter bodySlot).length = 1 := by
  cases head with
  | expression present => cases present <;> cases test <;> cases inc <;> exact ⟨rfl,rfl⟩
  | variables | lexical => cases test <;> cases inc <;> exact ⟨rfl,rfl⟩

private theorem allowed {k : NT}
    (pass : permitted (position (.production k ts ρ xs)) = true) :
    k ∈ [NT.Expression,.VariableDeclarationList,.LexicalDeclaration,.Statement] := by
  rw [position] at pass
  unfold ForOfAudit.role at pass
  split at pass
  · contradiction
  · exact List.contains_iff_mem.mp pass

private theorem one (site : Site ctx (.production .ForStatement ts ρ xs)) :
    (∀ y ∈ xs, permitted (position y) = true) ∧
    (xs.filter (bodySlot ∘ position)).length = 1 := by
  obtain ⟨_,generated⟩ := generated site
  obtain ⟨head,test,inc,layout⟩ := Flow.Classic.shape generated
  have facts := projection head test inc
  dsimp only at facts
  rw [←layout,List.all_map,List.filter_map,List.length_map] at facts
  exact ⟨List.all_eq_true.mp facts.1,facts.2⟩

private theorem bodySlot_eq (pass : permitted (position x) = true) :
    (bodySlot ∘ position) x = (x.symbol == some .Statement) := by
  cases x with
  | terminal => rfl
  | token => contradiction
  | production =>
    have m := allowed pass
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> rfl

private theorem lexicalChild (site : Site ctx (.production .LexicalDeclaration us σ ys)) :
    Flow.Classic.child (.production .LexicalDeclaration us σ ys) = true := by
  change (!containsUsing _ || Flow.Classic.resource ys) = true
  cases has : containsUsing (.production .LexicalDeclaration us σ ys) with
  | false => rfl
  | true =>
    have form := lexical_resource (ts := []) (ρ := σ) (us := []) (σ := σ) site has
    unfold StaticSeries.Resources.resource at form
    split at form
    · rename_i e
      cases e
      exact form
    · contradiction


private theorem guard (site : Site ctx (.production .ForStatement ts ρ xs)) :
    direct (.production .ForStatement ts ρ xs) .Initializer = none ∧
      checkIteration {} false (.production .ForStatement ts ρ xs) = .ok () := by
  have absent : direct (.production .ForStatement ts ρ xs) .Initializer = none := by
    apply List.find?_eq_none.mpr
    intro y mem
    have p := (one site).1 y mem
    cases y with
    | terminal => exact Bool.eq_false_iff.mp rfl
    | token => contradiction
    | production =>
      have m := allowed p
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl <;> exact Bool.eq_false_iff.mp rfl
  refine ⟨absent,?_⟩
  obtain ⟨_,_,_,_,ok,loc,mode,same⟩ := site
  obtain ⟨q,pass,_⟩ := Flow.validation_at ok loc mode same (.self _)
  change checkIteration {{ctx.cfg with strict := q} with annexB := ctx.cfg.annexB || ctx.realm.browser}
    (ctx.realm.browser || ctx.opts.legacyCallTargets) (.production .ForStatement ts ρ xs) = _ at pass
  simpa only [checkIteration,absent,Option.isSome_none,Bool.false_eq_true,ite_false,Node.symbol]
    using pass

private theorem plain (site : Site ctx (.production .ForStatement ts ρ xs))
    (mem : Node.production .Statement us σ ys ∈ xs) :
    isLabelledFunction (.production .Statement us σ ys) = false := by
  obtain ⟨all,uniq⟩ := one site
  rw [List.filter_congr (fun x m => bodySlot_eq (all x m))] at uniq
  obtain ⟨x,only⟩ := List.length_eq_one_iff.mp uniq
  have first : direct (.production .ForStatement ts ρ xs) .Statement =
      some (.production .Statement us σ ys) := by
    have hit : Node.production .Statement us σ ys ∈ xs.filter (·.symbol == some .Statement) :=
      List.mem_filter.mpr ⟨mem,rfl⟩
    rw [only,List.mem_singleton] at hit
    change xs.find? _ = _
    rw [←List.head?_filter,only,hit]
    rfl
  obtain ⟨absent,valid⟩ := guard site
  cases label : isLabelledFunction (.production .Statement us σ ys) with
  | false => rfl
  | true =>
    simp only [checkIteration,first,absent,Option.isSome_none,Bool.false_eq_true,ite_false,
      label,ite_true] at valid
    contradiction

/-- In the original configuration all classic loop header alternatives
have one body and no direct Initializer node. Child validation therefore
transfers the exact local guard, independent of the Annex B profile. -/
theorem classic (site : Site ctx (.production .ForStatement ts ρ xs)) :
    Flow.Classic.header ts ρ xs = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,by rw [(guard site).2]; rfl⟩
  intro y mem
  have p := (one site).1 y mem
  cases y with
  | terminal => rfl
  | token => contradiction
  | production =>
    have m := allowed p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · exact lexicalChild (site.down (child mem).position)
    · exact (Bool.not_eq_true' _).mpr (plain site mem)

/-- The iteration wrapper establishes the iteration bit. The ForStatement
itself propagates the supplied nesting context unchanged to its body. -/
theorem classic_child (site : Site ctx (.production .ForStatement ts ρ xs))
    (safe : Labels.inspect .nesting (.production .ForStatement ts ρ xs) l = false)
    (mem : Node.production .Statement us σ ys ∈ xs) :
    isLabelledFunction (.production .Statement us σ ys) = false ∧
      Labels.inspect .nesting (.production .Statement us σ ys) l = false := by
  refine ⟨plain site mem,?_⟩
  unfold Labels.inspect at safe
  rw [Node.fold,Supplemental.fold_children] at safe
  change (xs.map (Labels.inspect .nesting)).any (· l) = false at safe
  rw [List.any_map] at safe
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp safe _ mem)

end Ecma262.Runtime.ExpressionCoverage.Total
