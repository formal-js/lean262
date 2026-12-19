module

public import Ecma262.Runtime.ImportAudit.Restore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar SourceCode
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem sortedWith (ok : withClauseToAttributes (Node.production .WithClause ts ρ nodes) =
    .ok attrs) : attrs.Pairwise (fun a b => a.key.val ≤ b.key.val) := by
  unfold withClauseToAttributes at ok
  rw [Node.fold] at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | cases ok; first | exact List.Pairwise.nil | exact sorted _ | grind

theorem requestFrom_ok (ok : requestFrom src attrs = .ok q) : Canonical q := by
  unfold requestFrom at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | skip
  all_goals
    cases ok
    refine ⟨of_decide_eq_true (by assumption),?_⟩
    first | exact List.Pairwise.nil | exact sortedWith (by assumption)

structure Requests (m : ModuleSyntax) : Prop where
  canonical : ∀ q ∈ m.requests, Canonical q
  distinct : m.requests.Nodup
  present : ∀ e ∈ m.imports, e.request ∈ m.requests

theorem Requests.empty (m : ModuleSyntax) (req : m.requests = []) (imp : m.imports = []) :
    Requests m := by constructor <;> simp [req,imp]

private theorem validExport {n : Node} (ok : exportDeclarationSyntax n = .ok m) :
    Requests m := by
  unfold exportDeclarationSyntax at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | cases ok
  all_goals first | exact .empty _ rfl rfl | skip
  all_goals
    constructor
    · intro q mem
      cases List.mem_singleton.mp mem
      exact requestFrom_ok (by assumption)
    · simp
    · intro e mem; cases mem

private theorem entry_request (ok : entry q x = .ok e) : e.request = q := by
  unfold entry at ok
  simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | cases ok; rfl

theorem all_requests {xs : List Spec} (ok : xs.mapM (entry q) = .ok es) :
    ∀ e ∈ es, e.request = q := by
  induction xs generalizing es with
  | nil => cases ok; simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Bind.bind,pure,Except.bind,Except.pure] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    intro e mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact entry_request (by assumption)
    · exact ih (by assumption) _ tail

theorem Row.requests (item : Row b xs) (ok : moduleSyntax (b.node .ModuleItem) = .ok m) :
    Requests m := by
  cases item with
  | declaration decl _ =>
    obtain ⟨q,eq,canonical,read,_⟩ := decl.valid ok
    have req : m.requests = [q] := congrArg ModuleSyntax.requests eq
    constructor
    · simp [req,canonical]
    · simp [req]
    · intro e mem
      simp [req,all_requests read e mem]
  | exported b => exact validExport (n := b.node .ExportDeclaration) ok
  | statement => cases ok; exact .empty _ rfl rfl

private theorem append_keys {qs ys : List ModuleRequest} (prior : ∀ q ∈ qs, Canonical q) (distinct : qs.Nodup)
    (more : ∀ q ∈ ys, Canonical q) :
    let result := ys.foldl addModuleRequest qs
    (∀ q ∈ result, Canonical q) ∧ result.Nodup ∧
      (∀ q, q ∈ result ↔ q ∈ qs ∨ q ∈ ys) ∧ qs <+: result := by
  induction ys generalizing qs with
  | nil => simp [distinct]; exact prior
  | cons y ys ih =>
    have tail : ∀ q ∈ ys, Canonical q := fun q mem => more q (.tail _ mem)
    have first := more y (.head _)
    simp only [List.foldl_cons,add_canonical first prior]
    by_cases mem : y ∈ qs
    · rw [ite_eq_left mem]
      obtain ⟨valid,nd,members,sub⟩ := ih prior distinct tail
      exact ⟨valid,nd,by intro q; rw [members,List.mem_cons]; grind,sub⟩
    · rw [ite_eq_right mem]
      have added : ∀ q ∈ qs ++ [y], Canonical q := by
        intro q member
        rcases List.mem_append.mp member with earlier|last
        · exact prior q earlier
        · cases List.mem_singleton.mp last; exact first
      have noRep : (qs ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨distinct,by simp,fun q m z last eq => by
          cases List.mem_singleton.mp last; subst q; contradiction⟩
      obtain ⟨valid,nd,members,sub⟩ := ih added noRep tail
      refine ⟨valid,nd,?_,(List.prefix_append _ _).trans sub⟩
      intro q; rw [members,List.mem_cons,List.mem_append,List.mem_singleton]; grind

theorem Requests.append (left : Requests m) (right : Requests n) :
    Requests (m.append n) ∧ m.requests <+: (m.append n).requests := by
  obtain ⟨ok,nd,members,sub⟩ := append_keys left.canonical left.distinct right.canonical
  refine ⟨⟨ok,nd,?_⟩,sub⟩
  intro e mem
  apply (members _).mpr
  exact (List.mem_append.mp mem).imp (left.present _) (right.present _)

theorem Rows.requests (rows : Rows b xs) (ok : moduleSyntax (b.node .ModuleItemList) = .ok m) :
    Requests m := by
  induction rows generalizing m with
  | first item => exact item.requests ok
  | @more prev xs b ys _ _ _ item ih =>
    change (do return (← moduleSyntax (prev.node .ModuleItemList)).append (← moduleSyntax (b.node .ModuleItem)) : ModuleResult ModuleSyntax) = .ok m at ok
    simp only [Bind.bind,pure,Except.bind,Except.pure] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ((ih (by assumption)).append (item.requests (by assumption))).1

theorem Module.requests (layout : Module tree xs) (ok : moduleSyntax tree = .ok m) :
    Requests m := by
  cases layout with
  | empty => cases ok; exact .empty _ rfl rfl
  | body items => exact items.requests ok

theorem Requests.members (left : Requests m) (right : Requests n) (q : ModuleRequest) :
    q ∈ (m.append n).requests ↔ q ∈ m.requests ∨ q ∈ n.requests :=
  (append_keys left.canonical left.distinct right.canonical).2.2.1 q

end Ecma262.Runtime.ImportAudit
