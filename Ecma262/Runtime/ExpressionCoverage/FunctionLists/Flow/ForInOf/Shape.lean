module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Header

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
open Grammar SourceCode ScriptSyntax LoopAudit Declarations
open StatementAudit.ForLoops (Checked Items position project)
open ForOfAudit (Mode Lhs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {root x y : Node} {ts us vs br it : Grammar.Stream}
  {ρ σ τ φ κ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {c cfg : Config} {p : Piece} {ps : List Piece} {ss : List Slot}
  {k j nt : NT}

open ASI SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained)

private theorem fit (p : Fits c ρ row xs) : xs.map position = row.map project := by
  induction p with
  | done => rfl
  | word _ _ ih => simp [position,project,spelling,ih]
  | token _ ih => simp [position,project,ih]
  | call _ _ _ ih => simp [position,project,ih]

private theorem replacement (parse : Parse c .AssignmentPattern args ts)
    (sub : Refines c (Grammar.root parse) revised) : position revised = some (.call .LeftHandSideExpression) := by
  cases parse with
  | call _ _ _ _ done =>
    cases done
    change Refines _ (.production .AssignmentPattern _ _ _) _ at sub
    have same : ∀ {a b}, Refines c a b → position a = position b := by intro a b h; cases h <;> rfl
    exact (same sub).symm

private theorem refined (p : Refines c (.production k ts ρ xs) revised)
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) :
    ∃ ys, revised = .production k ts ρ ys ∧ xs.map position = ys.map position := by
  cases p with
  | unchanged => exact ⟨_,rfl,rfl⟩
  | production below => exact ⟨_,rfl,Ecma262.Runtime.StatementAudit.ForLoops.mapChildren below⟩
  | assignment cover sym ctx parse sub more =>
    refine ⟨_,rfl,?_⟩
    rw [List.map_append,List.map_append,List.map_cons,List.map_cons,Ecma262.Runtime.StatementAudit.ForLoops.mapChildren more]
    have pre : position cover = some (.call .LeftHandSideExpression) := by
      cases cover <;> try contradiction
      · have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ctx).1).2
        contradiction
      · cases sym;rfl
    rw [pre,replacement parse sub]
  | _ => simp at kind


/-- Extract positions after restoring ASI spans and replacing a
destructuring left-hand side using the supplemental grammar. In a
function, unlike a script's outer list, Return can be enabled. -/
theorem row (p : Retained c .ForInOfStatement (.production .ForInOfStatement ts ρ xs)) :
    xs.map position ∈ (rows c .ForInOfStatement).map (List.map project) := by
  generalize eq : Node.production .ForInOfStatement ts ρ xs = x at p
  cases p with
  | make lic step marks =>
    obtain ⟨row,mem,f⟩ := layout (by rfl) lic
    obtain ⟨_,rfl,slots⟩ := refined step (.inr rfl)
    rw [LegacyAudit.production] at eq
    cases eq
    rw [Ecma262.Runtime.StatementAudit.ForLoops.restored,←slots,fit f]
    exact List.mem_map_of_mem mem

private def ordinaryRows :=
  [Mode.keys,.values,.asyncValues].flatMap fun mode =>
    [ForOfAudit.Origin.assignment,.variable,.lexical].map fun form =>
      (ForOfAudit.slots mode form).map some


theorem shape (p : Retained c .ForInOfStatement (.production .ForInOfStatement ts ρ xs))
    (pass : header ts ρ xs = true) :
    ∃ mode form, xs.map position = (ForOfAudit.slots mode form).map some := by
  have m := row p
  have eq : (rows c .ForInOfStatement).map (List.map project) = ordinaryRows ++
      (if c.annexB && !c.strict then [ForOfAudit.initialized.map some] else []) := by
    cases c with
    | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl
  rw [eq] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨mode,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨form,_,h⟩ := List.mem_map.mp m
    exact ⟨mode,form,h.symm⟩
  · split at m
    · have no := noAnnex pass
      rw [StatementAudit.ForLoops.annex (List.mem_singleton.mp m)] at no
      contradiction
    · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
