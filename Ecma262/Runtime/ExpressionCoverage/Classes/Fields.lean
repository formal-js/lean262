module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Fields.Initializer

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Fields
open Grammar ScriptSyntax LoopAudit SourceCode
open Objects (Gives)
open DeclarationAudit (children_cons children_nil terminal)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {ctx : Context} {root x y code : Node} {path : List Nat}
    {entry : Entry} {features : Features} {src : Source}

theorem Ready.below (h : Ready ctx root) (whereIs : Within root x) : Ready ctx x :=
  fun y loc => h y (whereIs.below loc)

theorem ready (ih : Smaller ctx root) : Ready ctx root :=
  fun y below p => (ih y below).typed (by decide) (by decide) p

/-- With static blocks and methods passed separately, every field is
discharged using only strict subexpressions, even the private and computed
cases. This statement is independent of the declaration entry mode. -/
theorem children (ih : Smaller (strict ctx) root)
    (noMethods : root.contains .MethodDefinition = false)
    (noBlocks : root.contains .ClassStaticBlock = false) : Children ctx root := by
  constructor
  · intro _ _ _ _ z _ whereIs p
    exact (ih z whereIs).typed (by decide) (by decide) p
  · intro _ _ _ _ z _ whereIs k m p path
    simp only [memberKinds,StatementAudit.Classes.elementKinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · obtain ⟨_,_,_,rfl⟩ := p.shape
      exact False.elim (Bool.noConfusion (noMethods.symm.trans (whereIs.position.contains rfl)))
    · exact member p ((ready ih).below whereIs.position) path
    · obtain ⟨_,_,_,rfl⟩ := p.shape
      exact False.elim (Bool.noConfusion (noBlocks.symm.trans (whereIs.position.contains rfl)))

theorem typed (p : Input ctx .ClassExpression x)
    (ok : CheckedTree entry features src root) (loc : Within root x)
    (ih : Smaller (strict ctx) x)
    (noMethods : x.contains .MethodDefinition = false)
    (noBlocks : x.contains .ClassStaticBlock = false) : Typed ctx x :=
  of_accepted ok loc (children ih noMethods noBlocks) p

/-- ClassElement retains its original syntax so static placement is
determined by the leading keyword, not the text of a field name. -/
structure Placement (ctx : Context) (x : Node) (path : List Nat) (y : Node)
    (isStaticField : Bool) (name : IR.MethodKey) (init : Option Node) : Prop where
  site : x.children[if isStaticField then 1 else 0]? = some y
  flag : isStatic x = isStaticField
  field : Field ctx y ((if isStaticField then 1 else 0)::path) name init
  elements : Gives ctx path x (.elements [⟨x,.field name init ((if isStaticField then 1 else 0)::path)⟩])

theorem placement {ctx : Context} (p : Input (strict ctx) .ClassElement x)
    (hasField : ∃ y ∈ x.children, y.symbol = some .FieldDefinition)
    (h : Ready (strict ctx) x) (path : List Nat) :
    ∃ y flag name init, Placement (strict ctx) x path y flag name init := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨r,mem,fit⟩ := row p.generated (.inr rfl)
  change r ∈ [_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases fit with | call _ last => cases last; simp [Node.children,Node.symbol] at hasField
  · cases fit with | word _ more =>
    cases more with | call _ last => cases last; simp [Node.children,Node.symbol] at hasField
  · cases fit with | call gen more =>
    cases more with | word _ last =>
    cases last
    obtain ⟨name,init,cert⟩ := field ⟨gen,p.valid.child (.head _) (fun _ => rfl)⟩
      (h.below (child (.head _)).position) (0::path)
    refine ⟨_,false,name,init,rfl,rfl,cert,?_⟩
    exact (element_compiler (ctx := ctx)
      (children_cons cert.compiled (children_cons terminal children_nil))).trans rfl
  · cases fit with | word kw more =>
    cases more with | call gen rest =>
    cases rest with | word _ last =>
    cases last
    obtain ⟨name,init,cert⟩ := field ⟨gen,p.valid.child (.tail _ (.head _)) (fun _ => rfl)⟩
      (h.below (child (.tail _ (.head _))).position) (1::path)
    refine ⟨_,true,name,init,rfl,?_,cert,?_⟩
    · exact beq_iff_eq.mpr kw
    · exact (element_compiler (ctx := ctx)
        (children_cons terminal (children_cons cert.compiled (children_cons terminal children_nil)))).trans rfl
  · cases fit with | call _ last => cases last; simp [Node.children,Node.symbol] at hasField
  · cases fit with | word _ last => cases last; simp [Node.children,Node.symbol] at hasField

theorem Placement.step {flag : Bool} {name : IR.MethodKey} {init : Option Node}
    (h : Placement ctx x path y flag name init)
    (δ : Dispatch) (proto ctor : ObjectId) :
    ∃ item, Gives ctx path x (.elements [item]) ∧
      ClassAudit.step δ (.ofConfig ctx.cfg) proto ctor (item.denote ctx.realm) =
        ReferenceRecords.followed (ClassAudit.field δ (if flag then ctor else proto)
          (name.denote ctx.realm) init
          ((if flag then 1 else 0)::path) (.ofConfig ctx.cfg))
          (fun f => ReferenceRecords.success (.field f)) := by
  refine ⟨_,h.elements,?_⟩
  simp only [ClassAudit.step,IR.ClassElement.denote,h.flag]
  rfl

end Ecma262.Runtime.ExpressionCoverage.Classes.Fields
