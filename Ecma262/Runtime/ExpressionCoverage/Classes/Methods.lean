module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Static
public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Placement

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Methods
open Grammar SourceCode ReferenceRecords MethodDefinitionAudit
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {root cls x node core tail body : Node} {path : List Nat} {name : IR.MethodKey}
    {k : MethodDefinitionAudit.Kind} {p : Parts} {w : Option Stream} {src : Source}

theorem at_element (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src root)
    (loc : Within root cls)
    (tag : cls.symbol = some .ClassExpression ∨ cls.symbol = some .ClassDeclaration)
    (aligned : ctx.cfg = {Entry.config .script (sourceFeatures ctx.realm ctx.opts) with strict := ctx.cfg.strict})
    (ih : Smaller (strict ctx) cls) (methods : Simple cls)
    (below : Below cls x) (input : Input (strict ctx) .ClassElement x)
    (hasMethod : ∃ y ∈ x.children, y.symbol = some .MethodDefinition) (path : List Nat) :
    ∃ node w k core p name, Placement ctx x path node w k core p name := by
  have checked := ready ok loc tag aligned ih methods
  exact placement input hasMethod ((Fields.ready ih).below below.position)
    (fun y pos => checked y (below.position.below pos)) path

theorem element_valid (valid : validClassTail tail = true)
    (found : Grammar.Classes.child tail .ClassBody = some body)
    (mem : x ∈ classElements body) : validClassElement x = true := by
  rw [validClassTail,found] at valid
  have checked : validClassBody body = true := (Bool.and_eq_true_iff.mp valid).1
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ mem

namespace Placement

variable (h : Placement ctx x path node w k core p name)
include h

theorem direct : classHasDirectSuper x = p.directSuper k := by
  rw [← h.method.shape.super]
  obtain ⟨_,_,_,rfl⟩ := h.method.shape.production
  obtain ⟨_,_,rfl⟩ := h.site
  cases w <;> rfl

theorem no_super (valid : validClassTail tail = true)
    (found : Grammar.Classes.child tail .ClassBody = some body)
    (mem : x ∈ nonConstructorElements body) : p.directSuper k = false := by
  obtain ⟨member,kind⟩ := List.mem_filter.mp mem
  have check := element_valid valid found member
  have other := beq_iff_eq.mp kind
  rw [h.kind] at other
  rw [h.guard,classGuard,h.flag] at check
  split at other
  · contradiction
  · rename_i notCtor
    rw [ite_eq_right notCtor] at check
    simpa using (Bool.and_eq_true_iff.mp check).2

/-- Follow the actual search of the compiled element list back to the
source constructor. In a base class, neither its body nor its formal
parameters can contain a direct super call. -/
theorem selected (valid : validClassTail tail = true)
    (found : Grammar.Classes.child tail .ClassBody = some body)
    (choice : Grammar.constructorMethod body = some x) :
    validClassElement x = true ∧ classElementKind x = .constructorMethod ∧
      w = none ∧ k = .ordinary ∧
      (Grammar.Classes.child tail .ClassHeritage = none → p.directSuper k = false) := by
  have check := element_valid valid found (List.mem_of_find?_eq_some choice)
  have selected : classElementKind x = .constructorMethod := by
    simpa using (List.find?_some (p := fun z => classElementKind z == .constructorMethod) choice)
  obtain ⟨a,b⟩ := h.ordinary check selected
  refine ⟨check,selected,a,b,?_⟩
  intro noBase
  rw [validClassTail,found] at valid
  simp [noBase,choice,h.direct] at valid
  exact valid.2

theorem create (valid : validClassTail tail = true)
    (found : Grammar.Classes.child tail .ClassBody = some body)
    {tree : ClassSyntax} (order : tree.elements.map ClassElementSyntax.node = classElements body)
    (choice : ClassDefinition.constructor tree =
      some (IR.ClassElement.denote ctx.realm ⟨x,k.member (p.tree (strict ctx).cfg k core (sitePath w path)) name⟩))
    (δ : Dispatch) (className : Key ⊕ PrivateName) (proto parent : ObjectId) :
    let code := p.tree (strict ctx).cfg k core (sitePath w path)
    run δ (ClassDefinition.createConstructor ctx.realm tree className proto parent) =
      followed (followed (MethodDefinitionAudit.constructorMethod δ code (name.denote ctx.realm) proto
        parent) fun info =>
        followed (run δ (makeClassConstructor info.closure)) fun _ =>
        followed (run δ (setFunctionName info.closure className)) fun _ =>
        success info.closure) (fun ctor => ClassAudit.finalize δ ctx.realm tree proto ctor) := by
  have syntaxChoice := ClassDefinition.constructor_agrees tree body order
  rw [choice] at syntaxChoice
  obtain ⟨check,selected,_⟩ := h.selected valid found syntaxChoice.symm
  rw [ClassAudit.run_create,ClassAudit.constructorEffect,choice,h.choose check selected]

end Placement
end Ecma262.Runtime.ExpressionCoverage.Classes.Methods
