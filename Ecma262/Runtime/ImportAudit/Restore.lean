module

public import Ecma262.Runtime.ImportAudit.Changes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ASI SourceCode
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

private theorem Clause.restore (shape : Clause nt b xs) (change : Edited cfg (b.node nt) y) :
    ∃ c : Branch, ∃ ys, y = c.node nt ∧ Clause nt c ys := by
  induction shape generalizing y with
  | defaultName ok =>
    obtain ⟨_,_,rfl,id⟩ := change.n1 (by decide)
    obtain ⟨_,rfl,post⟩ := ok.restore id
    exact ⟨⟨_,_,_⟩,_,rfl,.defaultName post⟩
  | namespaceObject ok =>
    obtain ⟨_,_,_,_,rfl,star,word,id⟩ := change.n3 (by decide)
    obtain ⟨_,rfl,post⟩ := ok.restore id
    rw [star.terminal,word.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.namespaceObject post⟩
  | same ok =>
    obtain ⟨_,_,rfl,id⟩ := change.n1 (by decide)
    obtain ⟨_,rfl,post⟩ := ok.restore id
    exact ⟨⟨_,_,_⟩,_,rfl,.same post⟩
  | alias ok =>
    obtain ⟨_,_,_,_,rfl,name,word,id⟩ := change.n3 (by decide)
    obtain ⟨_,rfl,post⟩ := ok.restore id
    obtain ⟨nm,rfl⟩ := name.leaf
    rw [word.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.alias (name := nm) post⟩
  | empty =>
    obtain ⟨_,_,_,rfl,l,u⟩ := change.n2 (by decide)
    rw [l.terminal,u.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.empty⟩
  | names _ ih =>
    obtain ⟨_,_,_,_,rfl,l,inner,u⟩ := change.n3 (by decide)
    obtain ⟨_,_,rfl,child⟩ := ih inner
    rw [l.terminal,u.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.names child⟩
  | trailing _ ih =>
    obtain ⟨_,_,_,_,_,rfl,l,inner,c,u⟩ := change.n4 (by decide)
    obtain ⟨_,_,rfl,child⟩ := ih inner
    rw [l.terminal,c.terminal,u.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.trailing child⟩
  | first _ ih =>
    obtain ⟨_,_,rfl,next⟩ := change.n1 (by decide)
    obtain ⟨_,_,rfl,child⟩ := ih next
    exact ⟨⟨_,_,_⟩,_,rfl,.first child⟩
  | single kind _ ih =>
    obtain ⟨_,_,rfl,next⟩ := change.n1 (by decide)
    obtain ⟨_,_,rfl,child⟩ := ih next
    exact ⟨⟨_,_,_⟩,_,rfl,.single kind child⟩
  | more _ _ lh rh =>
    obtain ⟨_,_,_,_,rfl,left,c,right⟩ := change.n3 (by decide)
    obtain ⟨_,_,rfl,prior⟩ := lh left
    obtain ⟨_,_,rfl,child⟩ := rh right
    rw [c.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.more prior child⟩
  | pair kind _ _ lh rh =>
    obtain ⟨_,_,_,_,rfl,left,c,right⟩ := change.n3 (by decide)
    obtain ⟨_,_,rfl,prior⟩ := lh left
    obtain ⟨_,_,rfl,child⟩ := rh right
    rw [c.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.pair kind prior child⟩

private theorem RawList.restore (shape : RawList b xs) (change : Edited cfg (b.node .WithEntries) y) :
    ∃ c : Branch, ∃ ys, y = c.node .WithEntries ∧ RawList c ys := by
  induction shape generalizing y with
  | last =>
    obtain ⟨_,_,_,_,rfl,key,colon,value⟩ := change.n3 (by decide)
    obtain ⟨k,rfl⟩ := key.leaf
    rw [colon.terminal,value.token]
    exact ⟨⟨_,_,_⟩,_,rfl,.last (k := k)⟩
  | more _ ih =>
    obtain ⟨_,_,_,_,_,_,rfl,key,colon,value,comma,rest⟩ := change.n5 (by decide)
    obtain ⟨k,rfl⟩ := key.leaf
    obtain ⟨_,_,rfl,tail⟩ := ih rest
    rw [colon.terminal,value.token,comma.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.more (k := k) tail⟩

private theorem With.restore (shape : With b xs) (change : Edited cfg (b.node .WithClause) y) :
    ∃ c : Branch, ∃ ys, y = c.node .WithClause ∧ With c ys := by
  cases shape with
  | empty =>
    obtain ⟨_,_,_,_,rfl,w,l,u⟩ := change.n3 (by decide)
    rw [w.terminal,l.terminal,u.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.empty⟩
  | entries raw =>
    obtain ⟨_,_,_,_,_,rfl,w,l,next,u⟩ := change.n4 (by decide)
    obtain ⟨_,_,rfl,attrs⟩ := raw.restore next
    rw [w.terminal,l.terminal,u.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.entries attrs⟩
  | trailing raw =>
    obtain ⟨_,_,_,_,_,_,rfl,w,l,next,comma,u⟩ := change.n5 (by decide)
    obtain ⟨_,_,rfl,attrs⟩ := raw.restore next
    rw [w.terminal,l.terminal,comma.terminal,u.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.trailing attrs⟩

private theorem Declaration.restore (shape : Declaration b raw)
    (change : Edited cfg (b.node .ImportDeclaration) y) :
    ∃ c : Branch, ∃ item, y = c.node .ImportDeclaration ∧ Declaration c item := by
  cases shape with
  | effect =>
    obtain ⟨_,_,_,_,rfl,w,src,last⟩ := change.n3 (by decide)
    obtain ⟨spec,rfl⟩ := src.leaf
    rw [w.terminal,last.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.effect spec⟩
  | effectWith _ attrs =>
    obtain ⟨_,_,_,_,_,rfl,w,src,a,last⟩ := change.n4 (by decide)
    obtain ⟨spec,rfl⟩ := src.leaf
    obtain ⟨_,_,rfl,ys⟩ := attrs.restore a
    rw [w.terminal,last.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.effectWith spec ys⟩
  | fromClause _ shape =>
    obtain ⟨_,_,_,_,_,rfl,w,clause,src,last⟩ := change.n4 (by decide)
    obtain ⟨spec,rfl⟩ := src.leaf
    obtain ⟨_,_,rfl,xs⟩ := shape.restore clause
    rw [w.terminal,last.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.fromClause spec xs⟩
  | fromWith _ shape attrs =>
    obtain ⟨_,_,_,_,_,_,rfl,w,clause,src,a,last⟩ := change.n5 (by decide)
    obtain ⟨spec,rfl⟩ := src.leaf
    obtain ⟨_,_,rfl,xs⟩ := shape.restore clause
    obtain ⟨_,_,rfl,ys⟩ := attrs.restore a
    rw [w.terminal,last.terminal]
    exact ⟨⟨_,_,_⟩,_,rfl,.fromWith spec xs ys⟩

private theorem Row.restore (shape : Row b xs) (change : Edited cfg (b.node .ModuleItem) y) :
    ∃ c : Branch, ∃ ys, y = c.node .ModuleItem ∧ Row c ys := by
  cases shape with
  | declaration decl plain =>
    obtain ⟨_,_,rfl,node⟩ := change.n1 (by decide)
    obtain ⟨_,_,rfl,ok⟩ := decl.restore node
    obtain ⟨_,mask,step,e⟩ := node
    have safe := (plain.refine step).restore mask
    rw [← e] at safe
    exact ⟨⟨_,_,_⟩,_,rfl,.declaration ok safe⟩
  | exported | statement =>
    obtain ⟨_,_,rfl,node⟩ := change.n1 (by decide)
    obtain ⟨b,rfl⟩ := node.leaf
    first | exact ⟨⟨_,_,_⟩,_,rfl,.exported b⟩ | exact ⟨⟨_,_,_⟩,_,rfl,.statement b⟩

private theorem Rows.restore (shape : Rows b xs) (change : Edited cfg (b.node .ModuleItemList) y) :
    ∃ c : Branch, ∃ ys, y = c.node .ModuleItemList ∧ Rows c ys := by
  induction shape generalizing y with
  | first row =>
    obtain ⟨_,_,rfl,node⟩ := change.n1 (by decide)
    obtain ⟨_,_,rfl,ok⟩ := row.restore node
    exact ⟨⟨_,_,_⟩,_,rfl,.first ok⟩
  | more _ row ih =>
    obtain ⟨_,_,_,rfl,x,y⟩ := change.n2 (by decide)
    obtain ⟨_,_,rfl,prior⟩ := ih x
    obtain ⟨_,_,rfl,ok⟩ := row.restore y
    exact ⟨⟨_,_,_⟩,_,rfl,.more prior ok⟩

theorem Module.restore (shape : Module x xs) (change : Edited cfg x y) :
    ∃ ys, Module y ys := by
  cases shape with
  | empty =>
    obtain ⟨_,rfl⟩ := change.n0 (by decide)
    exact ⟨_,.empty⟩
  | body rows =>
    obtain ⟨_,_,rfl,body⟩ := change.n1 (by decide)
    obtain ⟨_,_,rfl,list⟩ := body.n1 (by decide)
    obtain ⟨_,_,rfl,items⟩ := rows.restore list
    exact ⟨_,.body items⟩

theorem fromText (d : ASI.RefinedText cfg .Module [] src tree) : ∃ xs, Module tree xs := by
  cases d with
  | parsed _ parse _ refined =>
    obtain ⟨xs,layout⟩ := generated parse
    exact layout.restore ⟨_,_,refined.refines,rfl⟩

theorem topLevel (ok : Accepted .module features src tree) : checkTopLevel .module tree = .ok () := by
  have checked := ok.errors
  simp only [SourceCode.check,checkMode,Bind.bind,Except.bind] at checked
  split at checked <;> first | contradiction | exact checked

/-- Distinctness of imported locals follows even for mixed modules, after
all supplemental parses and automatic semicolon insertion. -/
theorem nodup (ok : Accepted .module features src tree) (parsed : moduleSyntax tree = .ok m) :
    (importedLocalNames m.imports).Nodup := by
  obtain ⟨_,layout⟩ := fromText ok.parsed
  exact (layout.names (topLevel ok) parsed).2

end Ecma262.Runtime.ImportAudit
