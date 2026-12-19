module

public import Ecma262.Runtime.ModuleCoverage.Expressions.Covered

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Expressions
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r : Realm} {opts : Options} {n x y : Node} {src : Source}
    {xs : List Article} {i : Nat} {before after : List Node}

theorem at_node (doc : Document n xs) (index : (ModuleBody.items n)[i]? = some x) :
    (∃ a part, Item part a ∧ a.node = x) ∧
      occurrence n (itemPath (ModuleBody.items n).length i) = some x := by
  rw [doc.items,List.getElem?_map] at index
  rw [doc.items,List.length_map]
  cases entry : xs[i]? with
  | none => rw [entry] at index; contradiction
  | some a =>
    rw [entry] at index
    cases index
    obtain ⟨⟨part,item⟩,pos⟩ := at_item doc (a := a) (List.mem_zipIdx_iff_getElem?.mpr entry)
    exact ⟨⟨a,part,item,rfl⟩,pos⟩

theorem header_code (doc : Document n xs) (mem : x ∈ ModuleBody.items n)
    (pass : header x = true) (r : Realm) (opts : Options) (i : Nat) :
    ModuleBody.item r i x opts = .ok empty := by
  obtain ⟨_,index⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨⟨a,part,item,rfl⟩,_⟩ := at_node doc index
  cases item with
  | imported => rfl
  | ordinary => contradiction
  | exported decl =>
    rw [Article.node,decl.compile]
    cases decl with
    | direct tag => rcases tag with rfl|rfl <;> contradiction
    | defaultDeclaration | defaultExpression => contradiction
    | _ => rfl

def Headers (nodes : List Node) := ∀ x ∈ nodes, header x = true

private theorem header_list {sectionNodes : List Node} (doc : Document n xs) (part : ∀ x ∈ sectionNodes, x ∈ ModuleBody.items n)
    (head : Headers sectionNodes) (r : Realm) (opts : Options) (start : Nat) :
    ((sectionNodes.zipIdx start).mapM fun (t,i) => ModuleBody.item r i t opts) =
      .ok (List.replicate sectionNodes.length empty) := by
  induction sectionNodes generalizing start with
  | nil => rfl
  | cons x rest ih =>
    rw [List.zipIdx_cons,List.mapM_cons,List.length_cons,List.replicate_succ]
    simp only [header_code doc (part _ (.head _)) (head _ (.head _)),
      ih (fun _ m => part _ (.tail _ m)) (fun _ m => head _ (.tail _ m))]
    rfl

def bodies (e : Syntax.Expr) (pre post : Nat) :=
  List.replicate pre empty ++ expressionBody e :: List.replicate post empty

theorem exact_items (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n xs) (order : ModuleBody.items n = before ++ x :: after)
    (first : Headers before) (last : Headers after)
    (decl : Declaration x (.defaultExpression y)) (clean : core y = true) :
    ∃ e, translateBody r (ModuleBody.cfg r) opts y [before.length] = .ok (.expr e) ∧
      Metadata (context r opts) y e ∧
      translateItems r opts xs = .ok (bodies e before.length after.length) := by
  have index : (ModuleBody.items n)[before.length]? = some x := by
    rw [order,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl
  have pos := (at_node doc index).2
  have site : occurrence n (itemPath (ModuleBody.items n).length before.length ++ [2]) = some y :=
    occurrence_append pos (by cases decl; rfl)
  have code : Typed (context r opts) y := by
    cases decl
    exact typed ok site clean (by decide) (by decide)
  obtain ⟨e,done,md⟩ := translated ok site code [before.length]
  have prev := header_list doc (fun z m => order.symm ▸ List.mem_append_left (x :: after) m)
    first r opts 0
  have rest := header_list doc (fun z m => order.symm ▸ List.mem_append_right before (.tail x m))
    last r opts (before.length+1)
  have body := (expression_compile decl done).1
  refine ⟨e,done,md,?_⟩
  unfold translateItems bodies
  rw [← doc.translate,order,List.zipIdx_append,Nat.zero_add,List.mapM_append,List.zipIdx_cons,
    List.mapM_cons,prev]
  simp only [body,rest]
  rfl

end Ecma262.Runtime.ModuleCoverage.Expressions
