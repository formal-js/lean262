module

public import Ecma262.Runtime.ImportAudit.Names

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ASI
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Refinement followed by the residual source-span restoration at a
subtree. Token leaves retain their lexical parses unchanged. -/
def Edited (cfg : Config) (x y : Node) :=
  ∃ t mask, Refines cfg x t ∧ y = restoreSpans mask t

private def tags : List NT :=
  [.Module,.ModuleBody,.ModuleItemList,.ModuleItem,.ImportDeclaration,.ImportedBinding,
   .BindingIdentifier,.Identifier,.ImportedDefaultBinding,.NameSpaceImport,.ImportSpecifier,
   .ImportsList,.NamedImports,.ImportClause,.WithClause,.WithEntries]

private theorem plain (tag : nt ∈ tags) (ref : Refines cfg (.production nt ts ρ xs) t) :
    ∃ ys, t = .production nt ts ρ ys ∧ RefinesChildren cfg xs ys := by
  cases ref with
  | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
  | production child => exact ⟨_,rfl,child⟩
  | assignment _ _ use =>
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at tag
    repeat' first | (rcases tag with rfl|tag) | subst nt
    all_goals simp [Supplemental.assignmentContext] at use
  | _ => simp [tags] at tag

theorem Edited.leaf {b : Branch} (change : Edited cfg (b.node nt) y) :
    ∃ c : Branch, y = c.node nt := by
  cases b
  obtain ⟨_,_,p,rfl⟩ := change
  unfold Branch.node at p
  cases p <;> exact ⟨⟨_,_,_⟩,rfl⟩

theorem Edited.terminal (change : Edited cfg (.terminal ts) y) : y = .terminal ts := by
  obtain ⟨_,_,p,rfl⟩ := change
  cases p; rfl

theorem Edited.token (change : Edited cfg (.token nt t xs) y) : y = .token nt t xs := by
  obtain ⟨_,_,p,rfl⟩ := change
  cases p; rfl

theorem Edited.n0 (change : Edited cfg (.production nt ts ρ []) y)
    (tag : nt ∈ tags) : ∃ mask ,
    y = .production nt (written mask ts) ρ [] := by
  obtain ⟨_,mask,p,rfl⟩ := change
  obtain ⟨_,rfl,rest0⟩ := plain tag p
  cases rest0
  exact ⟨mask,rfl⟩

theorem Edited.n1 (change : Edited cfg (.production nt ts ρ [x0]) y)
    (tag : nt ∈ tags) : ∃ mask y0,
    y = .production nt (written mask ts) ρ [y0] ∧
      Edited cfg x0 y0 := by
  obtain ⟨_,mask,p,rfl⟩ := change
  obtain ⟨_,rfl,rest0⟩ := plain tag p
  cases rest0; rename_i y0 _ p0 rest1
  cases rest1
  exact ⟨mask,_, rfl,
    ⟨_,mask,p0,rfl⟩⟩

theorem Edited.n2 (change : Edited cfg (.production nt ts ρ [x0,x1]) y)
    (tag : nt ∈ tags) : ∃ mask y0 y1,
    y = .production nt (written mask ts) ρ [y0,y1] ∧
      Edited cfg x0 y0 ∧
      Edited cfg x1 y1 := by
  obtain ⟨_,mask,p,rfl⟩ := change
  obtain ⟨_,rfl,rest0⟩ := plain tag p
  cases rest0; rename_i y0 _ p0 rest1
  cases rest1; rename_i y1 _ p1 rest2
  cases rest2
  exact ⟨mask,_, _, rfl,
    ⟨_,mask,p0,rfl⟩,
    ⟨_,(mask.drop y0.span.length),p1,rfl⟩⟩

theorem Edited.n3 (change : Edited cfg (.production nt ts ρ [x0,x1,x2]) y)
    (tag : nt ∈ tags) : ∃ mask y0 y1 y2,
    y = .production nt (written mask ts) ρ [y0,y1,y2] ∧
      Edited cfg x0 y0 ∧
      Edited cfg x1 y1 ∧
      Edited cfg x2 y2 := by
  obtain ⟨_,mask,p,rfl⟩ := change
  obtain ⟨_,rfl,rest0⟩ := plain tag p
  cases rest0; rename_i y0 _ p0 rest1
  cases rest1; rename_i y1 _ p1 rest2
  cases rest2; rename_i y2 _ p2 rest3
  cases rest3
  exact ⟨mask,_, _, _, rfl,
    ⟨_,mask,p0,rfl⟩,
    ⟨_,(mask.drop y0.span.length),p1,rfl⟩,
    ⟨_,((mask.drop y0.span.length).drop y1.span.length),p2,rfl⟩⟩

theorem Edited.n4 (change : Edited cfg (.production nt ts ρ [x0,x1,x2,x3]) y)
    (tag : nt ∈ tags) : ∃ mask y0 y1 y2 y3,
    y = .production nt (written mask ts) ρ [y0,y1,y2,y3] ∧
      Edited cfg x0 y0 ∧
      Edited cfg x1 y1 ∧
      Edited cfg x2 y2 ∧
      Edited cfg x3 y3 := by
  obtain ⟨_,mask,p,rfl⟩ := change
  obtain ⟨_,rfl,rest0⟩ := plain tag p
  cases rest0; rename_i y0 _ p0 rest1
  cases rest1; rename_i y1 _ p1 rest2
  cases rest2; rename_i y2 _ p2 rest3
  cases rest3; rename_i y3 _ p3 rest4
  cases rest4
  exact ⟨mask,_, _, _, _, rfl,
    ⟨_,mask,p0,rfl⟩,
    ⟨_,(mask.drop y0.span.length),p1,rfl⟩,
    ⟨_,((mask.drop y0.span.length).drop y1.span.length),p2,rfl⟩,
    ⟨_,(((mask.drop y0.span.length).drop y1.span.length).drop y2.span.length),p3,rfl⟩⟩

theorem Edited.n5 (change : Edited cfg (.production nt ts ρ [x0,x1,x2,x3,x4]) y)
    (tag : nt ∈ tags) : ∃ mask y0 y1 y2 y3 y4,
    y = .production nt (written mask ts) ρ [y0,y1,y2,y3,y4] ∧
      Edited cfg x0 y0 ∧
      Edited cfg x1 y1 ∧
      Edited cfg x2 y2 ∧
      Edited cfg x3 y3 ∧
      Edited cfg x4 y4 := by
  obtain ⟨_,mask,p,rfl⟩ := change
  obtain ⟨_,rfl,rest0⟩ := plain tag p
  cases rest0; rename_i y0 _ p0 rest1
  cases rest1; rename_i y1 _ p1 rest2
  cases rest2; rename_i y2 _ p2 rest3
  cases rest3; rename_i y3 _ p3 rest4
  cases rest4; rename_i y4 _ p4 rest5
  cases rest5
  exact ⟨mask,_, _, _, _, _, rfl,
    ⟨_,mask,p0,rfl⟩,
    ⟨_,(mask.drop y0.span.length),p1,rfl⟩,
    ⟨_,((mask.drop y0.span.length).drop y1.span.length),p2,rfl⟩,
    ⟨_,(((mask.drop y0.span.length).drop y1.span.length).drop y2.span.length),p3,rfl⟩,
    ⟨_,((((mask.drop y0.span.length).drop y1.span.length).drop y2.span.length).drop y3.span.length),p4,rfl⟩⟩

theorem BindingSyntax.restore (binding : BindingSyntax b)
    (change : Edited cfg (b.node .ImportedBinding) y) :
    ∃ c : Branch, y = c.node .ImportedBinding ∧ BindingSyntax c := by
  cases binding with
  | name =>
    obtain ⟨_,_,rfl,id⟩ := change.n1 (by decide)
    obtain ⟨_,_,rfl,child⟩ := id.n1 (by decide)
    obtain ⟨_,_,rfl,tok⟩ := child.n1 (by decide)
    rw [tok.token]
    exact ⟨⟨_,_,_⟩,rfl,.name⟩
  | reserved bad shape =>
    obtain ⟨_,_,rfl,id⟩ := change.n1 (by decide)
    obtain ⟨mask,_,rfl,t⟩ := id.n1 (by decide)
    rw [t.terminal]
    refine ⟨⟨_,_,_⟩,rfl,.reserved bad ?_⟩
    rcases shape with rfl|rfl <;> cases mask with
    | nil => simp [written]
    | cons flag rest => cases rest <;> cases flag <;> simp [written]

end Ecma262.Runtime.ImportAudit
