module

public import Ecma262.Runtime.ImportAudit.Requests
public import Ecma262.Runtime.SourceTranslation.Statements

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ScriptSyntax
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def wrappers := [.Module,.ModuleBody,.ModuleItemList,.ModuleItem] ++ importTags

/-- Import declarations contain no executable syntax. In particular neither
an IdentifierName nor a string literal contributes a label or a use of super. -/
structure Clean (n : Node) : Prop where
  labels : ∀ mode ctx, Labels.inspect mode n ctx = false
  privateValid : allPrivateIdentifiersValid n [] = true
  contains : ∀ q ∈ SourceTranslation.questions, (n.symbol == some q) = false ∧
    containsNonterminal n q = false

variable {xs : List Node} {nt : NT} {ts : Stream} {ρ : Env}

private theorem no_search (ok : ∀ x ∈ xs, Clean x) (tag : nt ∈ wrappers)
    (q : NT) (goal : q ∈ SourceTranslation.questions) :
    containsNonterminal (.production nt ts ρ xs) q = false := by
  let children := xs.zip (xs.map (Node.fold (Contains.foldStep (.nt q))))
  have clear :
      (children.any fun (child,r) => Contains.instanceOf child (.nt q) || r.found) = false := by
    unfold children
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨name,absent⟩ := (ok x (.head _)).contains q goal
      unfold containsNonterminal containsSymbol at absent
      simp only [List.map_cons,List.zip_cons_cons,List.any_cons,Contains.instanceOf,
        name,absent,Bool.false_or]
      exact ih (fun y m => ok y (.tail _ m))
  unfold containsNonterminal containsSymbol
  rw [Node.fold,Supplemental.fold_children]
  change Contains.search (.nt q) nt children = false
  simp only [wrappers,importTags,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
  repeat' first | exact clear | (rcases tag with rfl | tag) | subst nt

private theorem private_valid (ok : ∀ x ∈ xs, Clean x) (tag : nt ∈ wrappers) :
    allPrivateIdentifiersValid (.production nt ts ρ xs) [] = true := by
  have plain : (xs.map allPrivateIdentifiersValid).all (· []) = true := by
    rw [List.all_eq_true]
    intro f mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact (ok x m).privateValid
  unfold allPrivateIdentifiersValid
  rw [Node.fold,Supplemental.fold_children]
  simp only [wrappers,importTags,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
  repeat' first | exact plain | (rcases tag with rfl | tag) | subst nt

private theorem no_labels (ok : ∀ x ∈ xs, Clean x) (tag : nt ∈ wrappers)
    (mode : Labels.Check) (ctx : Labels.Context) :
    Labels.inspect mode (.production nt ts ρ xs) ctx = false := by
  have clear (s : Labels.Context) : (xs.map (Labels.inspect mode)).any (· s) = false := by
    simp only [List.any_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.any_cons,Function.comp_apply,(ok x (.head _)).labels, Bool.false_or]
      exact ih (fun y m => ok y (.tail _ m))
  unfold Labels.inspect
  rw [Node.fold,Supplemental.fold_children]
  simp only [wrappers,importTags,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
  repeat' first | exact rfl | exact clear _ | (rcases tag with rfl | tag) | subst nt

private theorem Clean.parent (tag : nt ∈ wrappers) (ok : ∀ x ∈ xs, Clean x) :
    Clean (.production nt ts ρ xs) := by
  refine ⟨no_labels ok tag,private_valid ok tag,
    fun q mem => ⟨?_,no_search ok tag q mem⟩⟩
  simp only [wrappers,importTags,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
  simp only [SourceTranslation.questions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  repeat' first | rfl | (rcases tag with rfl | tag) | subst nt

theorem Plain.clean (plain : Plain x) : Clean x := by
  induction plain with
  | word => exact ⟨fun _ _ => rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | token kind =>
    rcases kind with rfl | rfl
    all_goals
      refine ⟨fun _ _ => rfl,rfl,fun q mem => ⟨?_,rfl⟩⟩
      simp only [SourceTranslation.questions,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> rfl
  | branch tag _ ih => exact .parent (List.mem_append_right _ tag) ih

/-- Only declarations, with no statement items or exports. This predicate
depends solely on the syntax, never on a translation result. -/
def Only (tree : Node) := ∀ n ∈ ModuleBody.items tree, ∃ b : Branch, n = b.node .ImportDeclaration

theorem Row.clean (row : Row b rs) (only : Only (b.node .ModuleItem)) :
    Clean (b.node .ModuleItem) := by
  cases row with
  | declaration _ plain =>
    exact .parent (by decide) (List.forall_mem_cons.mpr ⟨plain.clean,by simp⟩)
  | statement b | exported b =>
    obtain ⟨_,bad⟩ := only _ (.head _)
    cases bad

theorem Rows.clean (rows : Rows b rs) (only : Only (b.node .ModuleItemList)) :
    Clean (b.node .ModuleItemList) := by
  induction rows with
  | @first b _ _ _ item =>
    apply Clean.parent (by decide)
    simp
    apply item.clean
    intro x mem
    exact only _ (List.mem_append_left _ mem)
  | @more prev xs b ys _ _ _ item ih =>
    apply Clean.parent (by decide)
    simp
    exact ⟨ih (fun _ m => only _ (List.mem_append_left _ m)),
      item.clean (fun _ m => only _ (List.mem_append_right _ (List.mem_append_left _ m)))⟩

theorem Module.clean (form : Module tree rs) (only : Only tree) : Clean tree := by
  cases form with
  | empty => exact .parent (by decide) (by simp)
  | body items =>
    apply Clean.parent (by decide)
    simp
    apply Clean.parent (by decide)
    simp
    exact items.clean (fun _ m => only _ (List.mem_append_left _ (List.mem_append_left _ m)))

open SourceTranslation (simple closed_list)

def stubs (n : Nat) : List ScriptBody :=
  (List.replicate n IR.Stmt.empty).map simple

private theorem compiledItems (r : Realm) (opts : Options)
    (only : ∀ x ∈ xs, ∃ b : Branch, x = b.node .ImportDeclaration) (start : Nat) :
    ((xs.zipIdx start).mapM fun (n,i) => ModuleBody.item r i n opts) =
      .ok (stubs xs.length) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y m => only y (.tail _ m)) (start+1)
    obtain ⟨b,rfl⟩ := only _ (.head _)
    simp only [List.zipIdx_cons,List.mapM_cons,tail]
    rfl

private theorem noDecls (count : Nat) : (stubs count).flatMap blockDecls = [] := by
  induction count with
  | zero => rfl
  | succ _ ih => exact ih

def code (r : Realm) (tree : Node) (m : ModuleSyntax) : ModuleBody.Code :=
  ⟨m,[],[],ModuleBody.evaluation r (ScriptBody.list (stubs (ModuleBody.items tree).length))⟩

/-- For a module consisting solely of imports, the top-level check is
sufficient for compilation. Its scope is populated during linking. -/
theorem Module.compile (form : Module tree rs) (only : Only tree)
    (checked : SourceCode.checkTopLevel .module tree = .ok ()) (r : Realm) (opts : Options) :
    ∃ m, moduleSyntax tree = .ok m ∧ ModuleBody.compile r tree opts = .ok (code r tree m) := by
  obtain ⟨m,eq,valid⟩ := validateNames checked
  refine ⟨m,eq,?_⟩
  have safe := form.clean only
  have labels : validLabelsFor (ModuleBody.cfg r) tree = true := by
    simp [validLabelsFor,Grammar.validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
      containsUndefinedContinueTarget,safe.labels]
  have newTarget := (safe.contains .NewTarget (by decide)).2
  have superCall := (safe.contains .SuperCall (by decide)).2
  have superProp := (safe.contains .SuperProperty (by decide)).2
  have parts := compiledItems r opts only 0
  have ready : SourceTranslation.closed
      (ScriptBody.list (stubs (ModuleBody.items tree).length)) := closed_list _
  obtain ⟨br,ct,_,_,vars⟩ := ready
  simp only [ModuleBody.compile,eq,labels,parts,Bind.bind,Except.bind,valid,
    containsOutsideFunction,newTarget,superCall,superProp,safe.privateValid,blockVars,
    br,ct,vars,ite_true,Bool.not_true,noDecls]
  rfl

end Ecma262.Runtime.ImportAudit
