module

public import Ecma262.Runtime.MethodDefinitionAudit.Grammar
public import Ecma262.Runtime.ParameterAudit.Refinement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar ASI
open ParameterAudit (Frame)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

private inductive Moved (x : Node) : Node → Prop
  | restored (step : Refines c x y) (mask : List Bool) : Moved x (restoreSpans mask y)

private inductive Kids : List Node → List Node → Prop
  | nil : Kids [] []
  | cons (head : Moved x y) (tail : Kids xs ys) : Kids (x :: xs) (y :: ys)

private def restored : List Bool → List Node → List Node
  | _, [] => []
  | mask, x :: xs => restoreSpans mask x :: restored (mask.drop x.span.length) xs

private theorem fold (xs : List Node) (mask : List Bool) (rev : List Node) :
    ((xs.zip (xs.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse = rev.reverse ++ restored mask xs := by
  induction xs generalizing mask rev with
  | nil => simp [restored]
  | cons x xs ih => simp [restored,ih]

private theorem restoreNode (nt : NT) (ts : Stream) (env : Env)
    (xs : List Node) (mask : List Bool) :
    restoreSpans mask (.production nt ts env xs) =
      .production nt (written mask ts) env (restored mask xs) := by
  unfold restoreSpans
  rw [Node.fold,Supplemental.fold_children]
  exact congrArg (Node.production nt (written mask ts) env) (fold xs mask [])

private theorem Kids.change (step : RefinesChildren c xs ys) (mask : List Bool) :
    Kids xs (restored mask ys) := by
  induction step using RefinesChildren.rec (motive_1 := fun _ _ _ => True) generalizing mask with
  | nil => exact .nil
  | cons h _ _ ih => exact .cons (.restored h mask) (ih _)
  | _ => trivial

private theorem Moved.production (ok : nt ∈ [NT.MethodDefinition,.GeneratorMethod,.AsyncMethod,
    .AsyncGeneratorMethod,.ClassElementName]) (h : Moved (.production nt ts ρ xs) out) :
    ∃ span ys, out = .production nt span ρ ys ∧ Kids xs ys := by
  cases h with
  | @restored c _ step mask =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl
    all_goals
      cases step with
      | unchanged => exact ⟨_,_,restoreNode _ _ _ _ _,Kids.change (Ecma262.Grammar.RefinesChildren.refl c xs) mask⟩
      | production below => exact ⟨_,_,restoreNode _ _ _ _ _,Kids.change below mask⟩
      | assignment _ _ use => simp [Supplemental.assignmentContext] at use

private theorem Moved.terminal (h : Moved (.terminal ts) y) : y = .terminal ts := by
  cases h with | restored step mask => cases step; rfl

private theorem Moved.leaf {f : Frame} (h : Moved (f.node nt) y) :
    ∃ g : Frame, y = g.node nt := by
  cases h with
  | restored step mask =>
    rcases f with ⟨_,_,_⟩
    unfold Frame.node at step
    cases step <;> exact ⟨⟨_,_,_⟩,rfl⟩

private theorem Moved.name {f : Frame} (h : Moved (f.node .ClassElementName) y) (name : Name f) :
    ∃ g : Frame, y = g.node .ClassElementName ∧ Name g := by
  cases name with
  | property prop =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i member last
    cases last
    obtain ⟨g,rfl⟩ := member.leaf
    exact ⟨⟨_,_,_⟩,rfl,.property g⟩
  | privateId =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i member last
    cases last
    cases member with
    | restored step mask => cases step; exact ⟨⟨_,_,_⟩,rfl,.privateId⟩

private theorem Moved.formals {f : Frame} (h : Moved (f.node nt) y)
    (params : ParameterAudit.Layout nt f) : ParameterAudit.Form nt y := by
  cases h with | restored step mask => exact params.restore step mask


private theorem Layout.move (shape : Layout k node p) (operands : Operands k p)
    (h : Moved node out) : ∃ q, Layout k out q ∧ Operands k q := by
  obtain ⟨name,formal⟩ := operands
  cases shape with
  | ordinary key ps body =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i keyMove kids
    cases kids; rename_i a kids
    cases kids; rename_i paramMove kids
    cases kids; rename_i b kids
    cases kids; rename_i c kids
    cases kids; rename_i bodyMove kids
    cases kids; rename_i d kids
    cases kids
    rw [a.terminal]
    rw [b.terminal]
    rw [c.terminal]
    rw [d.terminal]
    obtain ⟨key,rfl,isKey⟩ := keyMove.name name
    obtain ⟨ps,rfl,isFormal⟩ := paramMove.formals formal
    obtain ⟨body,rfl⟩ := bodyMove.leaf
    exact ⟨_,.ordinary key ps body,isKey,isFormal⟩
  | getter key body kw =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i w kids
    cases kids; rename_i keyMove kids
    cases kids; rename_i a kids
    cases kids; rename_i b kids
    cases kids; rename_i c kids
    cases kids; rename_i bodyMove kids
    cases kids; rename_i d kids
    cases kids
    rw [w.terminal]
    rw [a.terminal]
    rw [b.terminal]
    rw [c.terminal]
    rw [d.terminal]
    obtain ⟨key,rfl,isKey⟩ := keyMove.name name
    obtain ⟨body,rfl⟩ := bodyMove.leaf
    exact ⟨_,.getter key body kw,isKey,.empty⟩
  | setter key ps body kw =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i w kids
    cases kids; rename_i keyMove kids
    cases kids; rename_i a kids
    cases kids; rename_i paramMove kids
    cases kids; rename_i b kids
    cases kids; rename_i c kids
    cases kids; rename_i bodyMove kids
    cases kids; rename_i d kids
    cases kids
    rw [w.terminal]
    rw [a.terminal]
    rw [b.terminal]
    rw [c.terminal]
    rw [d.terminal]
    obtain ⟨key,rfl,isKey⟩ := keyMove.name name
    obtain ⟨ps,rfl,isFormal⟩ := paramMove.formals formal
    obtain ⟨body,rfl⟩ := bodyMove.leaf
    exact ⟨_,.setter key ps body kw,isKey,isFormal⟩
  | asynchronous key ps body =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i w kids
    cases kids; rename_i keyMove kids
    cases kids; rename_i a kids
    cases kids; rename_i paramMove kids
    cases kids; rename_i b kids
    cases kids; rename_i c kids
    cases kids; rename_i bodyMove kids
    cases kids; rename_i d kids
    cases kids
    rw [w.terminal]
    rw [a.terminal]
    rw [b.terminal]
    rw [c.terminal]
    rw [d.terminal]
    obtain ⟨key,rfl,isKey⟩ := keyMove.name name
    obtain ⟨ps,rfl,isFormal⟩ := paramMove.formals formal
    obtain ⟨body,rfl⟩ := bodyMove.leaf
    exact ⟨_,.asynchronous key ps body,isKey,isFormal⟩
  | generator key ps body =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i w kids
    cases kids; rename_i keyMove kids
    cases kids; rename_i a kids
    cases kids; rename_i paramMove kids
    cases kids; rename_i b kids
    cases kids; rename_i c kids
    cases kids; rename_i bodyMove kids
    cases kids; rename_i d kids
    cases kids
    rw [w.terminal]
    rw [a.terminal]
    rw [b.terminal]
    rw [c.terminal]
    rw [d.terminal]
    obtain ⟨key,rfl,isKey⟩ := keyMove.name name
    obtain ⟨ps,rfl,isFormal⟩ := paramMove.formals formal
    obtain ⟨body,rfl⟩ := bodyMove.leaf
    exact ⟨_,.generator key ps body,isKey,isFormal⟩
  | asyncGenerator key ps body =>
    obtain ⟨_,_,rfl,kids⟩ := h.production (by decide)
    cases kids; rename_i w kids
    cases kids; rename_i x kids
    cases kids; rename_i keyMove kids
    cases kids; rename_i a kids
    cases kids; rename_i paramMove kids
    cases kids; rename_i b kids
    cases kids; rename_i c kids
    cases kids; rename_i bodyMove kids
    cases kids; rename_i d kids
    cases kids
    rw [w.terminal]
    rw [x.terminal]
    rw [a.terminal]
    rw [b.terminal]
    rw [c.terminal]
    rw [d.terminal]
    obtain ⟨key,rfl,isKey⟩ := keyMove.name name
    obtain ⟨ps,rfl,isFormal⟩ := paramMove.formals formal
    obtain ⟨body,rfl⟩ := bodyMove.leaf
    exact ⟨_,.asyncGenerator key ps body,isKey,isFormal⟩

theorem Form.restore (form : Form node) (step : Refines cfg node out) (mask : List Bool) :
    Form (restoreSpans mask out) := by
  obtain ⟨k,core,p,method,operands⟩ := form
  have moved := Moved.restored step mask
  cases method with
  | direct flat layout =>
    obtain ⟨_,next,ops⟩ := layout.move operands moved
    exact ⟨_,_,_,.direct flat next,ops⟩
  | wrapped nested layout =>
    obtain ⟨_,_,eq,kids⟩ := moved.production (by decide)
    rw [eq]
    cases kids with
    | cons h z =>
      cases z
      obtain ⟨_,next,ops⟩ := layout.move operands h
      exact ⟨_,_,_,.wrapped nested next,ops⟩

theorem fromText (d : RefinedText c .MethodDefinition args source tree) : Form tree := by
  cases d with
  | parsed _ parse _ refined => exact (generated parse).restore refined.1 _

end Ecma262.Runtime.MethodDefinitionAudit
