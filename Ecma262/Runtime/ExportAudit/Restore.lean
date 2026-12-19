module

public import Ecma262.Runtime.ExportAudit.Assembly

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A descendant is refined and then receives the residual insertion
mask at its own position. Only productions have their spans rewritten. -/
private def Change (c : Config) (x y : Node) : Prop :=
  ∃ tree mask, Refines c x tree ∧ y = restoreSpans mask tree

private def regular : List NT :=
  [.Module,.ModuleBody,.ModuleItemList,.ModuleItem,.ExportDeclaration,.ExportFromClause,
   .NamedExports,.ExportsList,.ExportSpecifier,.ModuleExportName]

variable {c : Config} {nt : NT} {ts : Stream} {ρ : Env} {x y z : Node}

private theorem changes {xs : List Node} (ok : nt ∈ regular)
    (proof : Refines c (.production nt ts ρ xs) y) :
    ∃ ys, y = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  simp only [regular,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases proof with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production below => exact ⟨_,rfl,below⟩
    | assignment _ _ use => simp [Supplemental.assignmentContext] at use

private theorem Change.leaf (h : Change c (.production nt ts ρ cs) y) :
    ∃ us ds, y = .production nt us ρ ds := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  cases p <;> exact ⟨_,_,rfl⟩

private theorem Change.terminal (h : Change c (.terminal ts) y) : y = .terminal ts := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  cases p
  rfl

private theorem Change.token (h : Change c (.token nt t cs) y) : y = .token nt t cs := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  cases p
  rfl

private theorem Change.n0 (h : Change c (.production nt ts ρ []) y)
    (ok : nt ∈ regular) : ∃ us, y = .production nt us ρ [] := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  obtain ⟨_,rfl,h0⟩ := changes ok p
  cases h0
  exact ⟨_,rfl⟩

private theorem Change.n1 (h : Change c (.production nt ts ρ [x0]) y)
    (ok : nt ∈ regular) : ∃ us y0, y = .production nt us ρ [y0] ∧ Change c x0 y0 := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  obtain ⟨_,rfl,h0⟩ := changes ok p
  cases h0; rename_i y0 _ p0 h1
  cases h1
  exact ⟨_,_,rfl,⟨_,mask,p0,rfl⟩⟩

private theorem Change.n2 (h : Change c (.production nt ts ρ [x0,x1]) y)
    (ok : nt ∈ regular) : ∃ us y0 y1, y = .production nt us ρ [y0,y1] ∧ Change c x0 y0 ∧ Change c x1 y1 := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  obtain ⟨_,rfl,h0⟩ := changes ok p
  cases h0; rename_i y0 _ p0 h1
  cases h1; rename_i y1 _ p1 h2
  cases h2
  exact ⟨_,_,_,rfl,⟨_,mask,p0,rfl⟩,⟨_,(mask.drop y0.span.length),p1,rfl⟩⟩

private theorem Change.n3 (h : Change c (.production nt ts ρ [x0,x1,x2]) y)
    (ok : nt ∈ regular) : ∃ us y0 y1 y2, y = .production nt us ρ [y0,y1,y2] ∧
      Change c x0 y0 ∧
      Change c x1 y1 ∧
      Change c x2 y2 := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  obtain ⟨_,rfl,h0⟩ := changes ok p
  cases h0; rename_i y0 _ p0 h1
  cases h1; rename_i y1 _ p1 h2
  cases h2; rename_i y2 _ p2 h3
  cases h3
  exact ⟨_,_,_,_,rfl,
    ⟨_,mask,p0,rfl⟩,
    ⟨_,(mask.drop y0.span.length),p1,rfl⟩,
    ⟨_,((mask.drop y0.span.length).drop y1.span.length),p2,rfl⟩⟩

private theorem Change.n4 (h : Change c (.production nt ts ρ [x0,x1,x2,x3]) y)
    (ok : nt ∈ regular) : ∃ us y0 y1 y2 y3, y = .production nt us ρ [y0,y1,y2,y3] ∧
      Change c x0 y0 ∧
      Change c x1 y1 ∧
      Change c x2 y2 ∧
      Change c x3 y3 := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  obtain ⟨_,rfl,h0⟩ := changes ok p
  cases h0; rename_i y0 _ p0 h1
  cases h1; rename_i y1 _ p1 h2
  cases h2; rename_i y2 _ p2 h3
  cases h3; rename_i y3 _ p3 h4
  cases h4
  exact ⟨_,_,_,_,_,rfl,
    ⟨_,mask,p0,rfl⟩,
    ⟨_,(mask.drop y0.span.length),p1,rfl⟩,
    ⟨_,((mask.drop y0.span.length).drop y1.span.length),p2,rfl⟩,
    ⟨_,(((mask.drop y0.span.length).drop y1.span.length).drop y2.span.length),p3,rfl⟩⟩

private theorem Change.n5 (h : Change c (.production nt ts ρ [x0,x1,x2,x3,x4]) y)
    (ok : nt ∈ regular) : ∃ us y0 y1 y2 y3 y4, y = .production nt us ρ [y0,y1,y2,y3,y4] ∧
      Change c x0 y0 ∧
      Change c x1 y1 ∧
      Change c x2 y2 ∧
      Change c x3 y3 ∧
      Change c x4 y4 := by
  obtain ⟨tree,mask,p,rfl⟩ := h
  obtain ⟨_,rfl,h0⟩ := changes ok p
  cases h0; rename_i y0 _ p0 h1
  cases h1; rename_i y1 _ p1 h2
  cases h2; rename_i y2 _ p2 h3
  cases h3; rename_i y3 _ p3 h4
  cases h4; rename_i y4 _ p4 h5
  cases h5
  exact ⟨_,_,_,_,_,_,rfl,
    ⟨_,mask,p0,rfl⟩,
    ⟨_,(mask.drop y0.span.length),p1,rfl⟩,
    ⟨_,((mask.drop y0.span.length).drop y1.span.length),p2,rfl⟩,
    ⟨_,(((mask.drop y0.span.length).drop y1.span.length).drop y2.span.length),p3,rfl⟩,
    ⟨_,((((mask.drop y0.span.length).drop y1.span.length).drop y2.span.length).drop y3.span.length),p4,rfl⟩⟩

private theorem restoreSpelling {s : Spelling} (h : Change c s.node y) :
    ∃ u : Spelling, y = u.node := by
  rcases s with ⟨_,_,q,_,_⟩
  obtain ⟨_,_,rfl,leaf⟩ := h.n1 (by decide)
  rw [leaf.token]
  exact ⟨⟨_,_,q,_,_⟩,rfl⟩

private theorem restoreSpecifier (shape : Specifier x p) (h : Change c x y) :
    ∃ p, Specifier y p := by
  cases shape with
  | single =>
    obtain ⟨_,_,rfl,leaf⟩ := h.n1 (by decide)
    obtain ⟨_,rfl⟩ := restoreSpelling leaf
    exact ⟨_,.single _⟩
  | renamed =>
    obtain ⟨_,_,_,_,rfl,a,b,d⟩ := h.n3 (by decide)
    obtain ⟨_,rfl⟩ := restoreSpelling a
    obtain ⟨_,rfl⟩ := restoreSpelling d
    rw [b.terminal]
    exact ⟨_,.renamed _ _⟩

private theorem restoreSequence (shape : Sequence x ps) (h : Change c x y) :
    ∃ ps, Sequence y ps := by
  induction shape generalizing y with
  | single first =>
    obtain ⟨_,_,rfl,leaf⟩ := h.n1 (by decide)
    obtain ⟨_,first⟩ := restoreSpecifier first leaf
    exact ⟨_,.single first⟩
  | append _ last ih =>
    obtain ⟨_,_,_,_,rfl,a,b,d⟩ := h.n3 (by decide)
    obtain ⟨_,prior⟩ := ih a
    obtain ⟨_,last⟩ := restoreSpecifier last d
    rw [b.terminal]
    exact ⟨_,.append prior last⟩

private theorem restoreNamed (shape : Named x ps) (h : Change c x y) :
    ∃ ps, Named y ps := by
  cases shape with
  | empty =>
    obtain ⟨_,_,_,rfl,a,b⟩ := h.n2 (by decide)
    rw [a.terminal,b.terminal]
    exact ⟨_,.empty⟩
  | list seq =>
    obtain ⟨_,_,_,_,rfl,a,b,d⟩ := h.n3 (by decide)
    obtain ⟨_,seq⟩ := restoreSequence seq b
    rw [a.terminal,d.terminal]
    exact ⟨_,.list seq⟩
  | trailing seq =>
    obtain ⟨_,_,_,_,_,rfl,a,b,d,e⟩ := h.n4 (by decide)
    obtain ⟨_,seq⟩ := restoreSequence seq b
    rw [a.terminal,d.terminal,e.terminal]
    exact ⟨_,.trailing seq⟩

private theorem restoreFrom (shape : From x kind) (h : Change c x y) :
    ∃ kind, From y kind := by
  cases shape with
  | star =>
    obtain ⟨_,_,rfl,a⟩ := h.n1 (by decide)
    rw [a.terminal]
    exact ⟨_,.star⟩
  | namespaceObject =>
    obtain ⟨_,_,_,_,rfl,a,b,d⟩ := h.n3 (by decide)
    obtain ⟨_,rfl⟩ := restoreSpelling d
    rw [a.terminal,b.terminal]
    exact ⟨_,.namespaceObject _⟩
  | named names =>
    obtain ⟨_,_,rfl,a⟩ := h.n1 (by decide)
    obtain ⟨_,names⟩ := restoreNamed names a
    exact ⟨_,.named names⟩

private theorem restoreDeclaration (shape : Declaration x form) (h : Change c x y) :
    ∃ form, Declaration y form := by
  cases shape with
  | fromModule clause =>
    obtain ⟨_,_,_,_,_,rfl,a,b,d,e⟩ := h.n4 (by decide)
    obtain ⟨_,clause⟩ := restoreFrom clause b
    obtain ⟨_,_,rfl⟩ := d.leaf
    rw [a.terminal,e.terminal]
    exact ⟨_,.fromModule clause⟩
  | withAttributes clause =>
    obtain ⟨_,_,_,_,_,_,rfl,a,b,d,e,f⟩ := h.n5 (by decide)
    obtain ⟨_,clause⟩ := restoreFrom clause b
    obtain ⟨_,_,rfl⟩ := d.leaf
    obtain ⟨_,_,rfl⟩ := e.leaf
    rw [a.terminal,f.terminal]
    exact ⟨_,.withAttributes clause⟩
  | localList names =>
    obtain ⟨_,_,_,_,rfl,a,b,d⟩ := h.n3 (by decide)
    obtain ⟨_,names⟩ := restoreNamed names b
    rw [a.terminal,d.terminal]
    exact ⟨_,.localList names⟩
  | direct tag =>
    obtain ⟨_,_,_,rfl,a,b⟩ := h.n2 (by decide)
    obtain ⟨_,_,rfl⟩ := b.leaf
    rw [a.terminal]
    exact ⟨_,.direct tag⟩
  | defaultDeclaration tag =>
    obtain ⟨_,_,_,_,rfl,a,b,d⟩ := h.n3 (by decide)
    obtain ⟨_,_,rfl⟩ := d.leaf
    rw [a.terminal,b.terminal]
    exact ⟨_,.defaultDeclaration tag⟩
  | defaultExpression =>
    obtain ⟨_,_,_,_,_,rfl,a,b,d,e⟩ := h.n4 (by decide)
    obtain ⟨_,_,rfl⟩ := d.leaf
    rw [a.terminal,b.terminal,e.terminal]
    exact ⟨_,.defaultExpression⟩

private theorem restoreItem (shape : Item x a) (h : Change c x y) :
    ∃ item, Item y item := by
  cases shape with
  | ordinary =>
    obtain ⟨_,_,rfl,a⟩ := h.n1 (by decide)
    obtain ⟨_,_,rfl⟩ := a.leaf
    exact ⟨_,.ordinary⟩
  | imported =>
    obtain ⟨_,_,rfl,a⟩ := h.n1 (by decide)
    obtain ⟨_,_,rfl⟩ := a.leaf
    exact ⟨_,.imported⟩
  | exported decl =>
    obtain ⟨_,_,rfl,a⟩ := h.n1 (by decide)
    obtain ⟨_,decl⟩ := restoreDeclaration decl a
    exact ⟨_,.exported decl⟩

private theorem restoreArticles (shape : Articles x xs) (h : Change c x y) :
    ∃ items, Articles y items := by
  induction shape generalizing y with
  | first item =>
    obtain ⟨_,_,rfl,a⟩ := h.n1 (by decide)
    obtain ⟨_,item⟩ := restoreItem item a
    exact ⟨_,.first item⟩
  | more _ item ih =>
    obtain ⟨_,_,_,rfl,a,b⟩ := h.n2 (by decide)
    obtain ⟨_,prior⟩ := ih a
    obtain ⟨_,item⟩ := restoreItem item b
    exact ⟨_,.more prior item⟩

private theorem restoreDocument (shape : Document x xs) (h : Change c x y) :
    ∃ items, Document y items := by
  cases shape with
  | empty =>
    obtain ⟨_,rfl⟩ := h.n0 (by decide)
    exact ⟨_,.empty⟩
  | body articles =>
    obtain ⟨_,_,rfl,a⟩ := h.n1 (by decide)
    obtain ⟨_,_,rfl,b⟩ := a.n1 (by decide)
    obtain ⟨_,body⟩ := restoreArticles articles b
    exact ⟨_,.body body⟩

theorem module_text (parsed : ASI.RefinedText c .Module args src x) :
    ∃ items, Document x items := by
  cases parsed with
  | parsed _ parse _ refined =>
    obtain ⟨_,doc⟩ := generated_module parse
    exact restoreDocument doc ⟨_,_,refined.refines,rfl⟩

theorem export_text (parsed : ASI.RefinedText c .ExportDeclaration args src x) :
    ∃ form, Declaration x form ∧ moduleSyntax x = form.analyze ∧
      ∀ r opts i, ModuleBody.item r i x opts = translate r opts i form := by
  cases parsed with
  | parsed _ parse _ refined =>
    obtain ⟨_,decl⟩ := generated parse
    obtain ⟨_,decl⟩ := restoreDeclaration decl ⟨_,_,refined.refines,rfl⟩
    exact ⟨_,decl,decl.entries,decl.compile⟩

end Ecma262.Runtime.ExportAudit
