module

public import Ecma262.Runtime.StatementAudit.Exceptions.Sites
public import Ecma262.Runtime.StatementAudit.BlocksCompiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Exceptions
open Grammar ScriptSyntax LoopAudit SourceCode SourceAgreement.Localization
open Bindings (Retained)
open AnnexC StrictMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs : List Node}
    {pos path : List Nat} {cfg : Config} {ps : List ScriptBody}

private theorem contained (site : Route n pos x path) (hit : x.contains nt = true) :
    n.contains nt = true := by
  induction site with
  | self => exact hit
  | child _ _ index ih =>
    apply ih
    rw [Node.contains,Node.fold,Supplemental.fold_children]
    apply Bool.or_eq_true_iff.mpr
    exact .inr (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? index),hit⟩)

private theorem block_node (p : Retained c .Block x) :
    ∃ ts ρ xs, x = .production .Block ts ρ xs := by
  cases p with
  | make _ step => cases step <;> exact ⟨_,_,_,rfl⟩

theorem empty (plain : cfg.moduleGoal = false) :
    Block r opts cfg (.production .Block ts ρ [.terminal a,.terminal b]) path :=
  ⟨_,_,Blocks.empty rfl plain,rfl,rfl,rfl,rfl⟩

theorem block_of_list (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path.reverse =
      some (.production .Block ts ρ [.terminal a,x,.terminal b]))
    (modeAt : Inherit n path (.production .Block ts ρ [.terminal a,x,.terminal b]))
    (inner : compile r opts x (1::path) (config r (base r) n) false = .ok (.items ps))
    (names : Blocks.Normal (.production .Block ts ρ [.terminal a,x,.terminal b]) ps)
    (closed : Blocks.Closed ps) :
    Block r opts (config r (base r) n) (.production .Block ts ρ [.terminal a,x,.terminal b]) path := by
  have same : atPath (scriptIsStrict n) n path.reverse = some (scriptIsStrict n) := by
    have eq := modeAt (scriptIsStrict n) []
    rw [List.append_nil] at eq
    rw [eq]; cases scriptIsStrict n <;> rfl
  have checked : accepted r opts (config r (base r) n)
      (.production .Block ts ρ [.terminal a,x,.terminal b]) = .ok () := by
    unfold accepted config base
    simp only [Bool.or_self]
    exact (local_checked ok found same).1
  refine ⟨_,_,Blocks.body checked rfl names inner,?_,?_,closed.flags.1,closed.flags.2⟩
  · obtain ⟨_,scope,lex,_⟩ := names
    unfold lexicallyDeclaredNames
    rw [scope]
    exact lex
  · obtain ⟨_,scope,_,vars⟩ := names
    unfold varDeclaredNames
    rw [scope]
    exact vars

/-- All blocks empty, with either a direct identifier or no parameter.
The only required evidence is syntax, even if ASI restored the spans. -/
theorem ready_empty (blocks : s.tree.contains .StatementList = false)
    (simple : s.tree.contains .BindingPattern = false) : Ready r opts n y s k := by
  intro x path site _ _ nt tag p
  unfold Demand
  rw [tag]
  split
  · rename_i eq
    cases eq
    have hit : x.contains .BindingPattern = true := by
      cases x <;> rw [Node.contains,Node.fold] <;> simp only [tag,beq_self_eq_true,Bool.true_or]
    exact absurd (contained site hit) (by simp [simple])
  · rename_i eq
    cases eq
    obtain ⟨ts,ρ,xs,rfl⟩ := block_node p
    obtain ⟨row,member,h⟩ := projected p (by decide)
    change row ∈ [_,_] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · cases h with
      | word _ t =>
        cases t with
        | word _ z => cases z; exact empty rfl
    · cases h with
      | word _ t =>
        cases t with
        | call _ _ =>
          exact absurd (contained (nt := .StatementList) site (by rfl)) (by simp [blocks])
  · trivial

end Ecma262.Runtime.StatementAudit.Exceptions
