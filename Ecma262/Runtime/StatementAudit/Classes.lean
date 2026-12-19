module

public import Ecma262.Runtime.StatementAudit.ClassesElements

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Classes
open Grammar ScriptSyntax SourceCode
open LoopAudit (compile)
open DeclarationAudit (children_cons children_nil terminal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node}
    {s : Site} {k : NT} {ts us vs a : Stream} {ρ σ τ : Env} {xs ys : List Node}


/-- An accepted declaration supplies a strict binding, even in a sloppy
script. Its body uses the class environment and its declaration creates
one mutable lexical binding. The elements correspond in source order,
including constructor selection and removal from the remaining list. -/
theorem translation (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (ready : Ready r opts n y s .ClassDeclaration) :
    ∃ name h es, boundNames s.tree = .ok [name] ∧
      compile r opts s.tree s.path (config r (base r) n) s.tail =
        .ok (.body (ClassAudit.body (config r (base r) n) s.tree h es (some name))) ∧
      let tree := ClassAudit.syntaxTree r (config r (base r) n) s.tree h es
      ClassAudit.Corresponds tree s.tree ∧ tree.sourceFlags = {annexB := r.browser} := by
  obtain ⟨ts,ρ,xs,leaf⟩ := req.production
  cases named ok req leaf with | word first =>
  cases first with | call _ second =>
  cases second with | call t z =>
  cases z
  obtain ⟨name,boundName,binding⟩ := name_checked ok req leaf
  have valid := tail_checked ok req leaf
  have below : Below r opts n s.tree s.path := ready
  rw [leaf] at below
  obtain ⟨heritage,es,part,same⟩ := tail_compiled t (below.child (i := 2) (by decide) rfl) valid
  refine ⟨name,heritage,es,boundName,?_,?_,?_⟩
  · rw [leaf,req.noTail,assemble (nt := .ClassDeclaration) (cfg := config r (base r) n)
      (by decide) trivial (children_cons terminal (children_cons binding (children_cons part children_nil)))]
    rfl
  · apply ClassAudit.corresponds (n := some name)
    rw [leaf]
    simp only [ClassAudit.kw,ClassAudit.bindingPiece,List.cons_append,List.nil_append,List.flatMap_cons,
      ClassAudit.project,List.flatMap_nil,List.append_nil,List.nil_append,← same]
    simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.nil_append]
  · simp [ClassAudit.syntaxTree,SourceFlags.ofConfig,config,base]

theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (ready : Ready r opts n y s k) : Local r opts (config r (base r) n) y s := by
  subst k
  obtain ⟨name,h,es,names,compiled,_⟩ := translation ok req ready
  refine ⟨_,compiled,?_,rfl,rfl,rfl⟩
  obtain ⟨_,_,_,leaf⟩ := req.production
  have shape := (located req leaf).1
  rw [leaf] at shape names
  exact matched shape names (ClassAudit.body (config r (base r) n) s.tree h es (some name)) rfl rfl

theorem local_of_children (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (children : ChildrenReady r opts n y s k) : Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_of_children req kind children)

theorem local_simple (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (noBase : s.tree.contains .ClassHeritage = false)
    (noMethods : s.tree.contains .MethodDefinition = false)
    (noFields : s.tree.contains .FieldDefinition = false)
    (noBlocks : s.tree.contains .ClassStaticBlock = false) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_simple req kind noBase noMethods noFields noBlocks)

theorem local_plain (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (noBase : s.tree.contains .ClassHeritage = false)
    (noElements : s.tree.contains .ClassElement = false) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_plain noBase noElements)

end Ecma262.Runtime.StatementAudit.Classes
