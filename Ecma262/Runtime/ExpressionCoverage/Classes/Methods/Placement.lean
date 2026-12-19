module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Compiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Methods
open Grammar ScriptSyntax ReferenceRecords MethodDefinitionAudit
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x node core : Node} {path : List Nat} {name : IR.MethodKey}
    {k : MethodDefinitionAudit.Kind} {p : Parts} {w : Option Stream}

structure Placement (ctx : Context) (x : Node) (path : List Nat) (node : Node) (w : Option Stream)
    (k : MethodDefinitionAudit.Kind) (core : Node) (p : Parts) (name : IR.MethodKey) : Prop where
  site : ∃ ts ρ, x = classSite node w ts ρ
  keyword : ∀ word, w = some word → spelling word = [115,116,97,116,105,99]
  method : Certificate (strict ctx) node (sitePath w path) k core p name

theorem placement (input : Input (strict ctx) .ClassElement x)
    (hasMethod : ∃ y ∈ x.children, y.symbol = some .MethodDefinition)
    (keys : Fields.Ready (strict ctx) x) (methods : Ready (strict ctx) x) (path : List Nat) :
    ∃ node w k core p name, Placement ctx x path node w k core p name := by
  obtain ⟨_,_,_,rfl⟩ := input.shape
  obtain ⟨r,mem,fit⟩ := row input.generated (.inr rfl)
  change r ∈ [_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases fit with | call gen last =>
    cases last
    have sub : Input (strict ctx) .MethodDefinition _ :=
      ⟨gen,input.valid.child (.head _) (fun _ => rfl)⟩
    obtain ⟨k,core,p,name,cert⟩ := build sub (keys.below (child (.head _)).position)
      (methods _ (child (.head _)) sub) (0::path)
    exact ⟨_,none,k,core,p,name,⟨_,_,rfl⟩,by simp,cert⟩
  · cases fit with | word kw more =>
    cases more with | call gen last =>
    cases last
    have sub : Input (strict ctx) .MethodDefinition _ :=
      ⟨gen,input.valid.child (.tail _ (.head _)) (fun _ => rfl)⟩
    obtain ⟨k,core,p,name,cert⟩ := build sub (keys.below (child (.tail _ (.head _))).position)
      (methods _ (child (.tail _ (.head _))) sub) (1::path)
    exact ⟨_,some _,k,core,p,name,⟨_,_,rfl⟩,by intro word eq; cases eq; exact kw,cert⟩
  · cases fit with | call _ more =>
    cases more with | word _ last =>
    cases last
    simp [Node.children,Node.symbol] at hasMethod
  · cases fit with | word _ next =>
    cases next with | call _ more =>
    cases more with | word _ last =>
    cases last
    simp [Node.children,Node.symbol] at hasMethod
  · cases fit with | call _ last => cases last; simp [Node.children,Node.symbol] at hasMethod
  · cases fit with | word _ last => cases last; simp [Node.children,Node.symbol] at hasMethod

namespace Placement

variable (h : Placement ctx x path node w k core p name)
include h

theorem flag : isStatic x = w.isSome := by
  obtain ⟨_,_,_,rfl⟩ := h.method.shape.production
  obtain ⟨_,_,rfl⟩ := h.site
  cases w with
  | none => rfl
  | some word => exact beq_iff_eq.mpr (h.keyword word rfl)

theorem kind : classElementKind x =
    if !w.isSome && Grammar.Classes.named x Grammar.Classes.constructorName
    then .constructorMethod else .nonConstructorMethod := by
  obtain ⟨_,_,_,rfl⟩ := h.method.shape.production
  obtain ⟨_,_,rfl⟩ := h.site
  cases w <;> rfl

theorem elements :
    let tree := p.tree (strict ctx).cfg k core (sitePath w path)
    Gives (strict ctx) path x (.elements [⟨x,k.member tree name⟩]) := by
  obtain ⟨ts,ρ,rfl⟩ := h.site
  cases w with
  | none => exact class_element h.method.compiled
  | some word => exact static_element (h.keyword word rfl) h.method.compiled

theorem guard : validClassElement x = classGuard k p x := by
  obtain ⟨_,_,_,rfl⟩ := h.method.shape.production
  obtain ⟨_,_,rfl⟩ := h.site
  apply h.method.shape.class_check <;> cases w <;> rfl

theorem ordinary (valid : validClassElement x = true)
    (selected : classElementKind x = .constructorMethod) : w = none ∧ k = .ordinary := by
  rw [h.kind] at selected
  split at selected
  · rename_i yes
    rw [h.guard,classGuard,h.flag,ite_eq_left yes] at valid
    obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨by cases w <;> simp_all only [Option.isSome_some,Bool.not_true,Bool.false_and,
      Bool.false_eq_true],of_decide_eq_true test⟩
  · contradiction

/-- Non-constructors use the ordinary class element pass. Here even a
method literally named "constructor" is installed on the constructor
object when its production starts with the static keyword. -/
theorem step (other : classElementKind x = .nonConstructorMethod)
    (δ : Dispatch) (flags : SourceFlags) (proto ctor : ObjectId) :
    let tree := p.tree (strict ctx).cfg k core (sitePath w path)
    ClassAudit.step δ flags proto ctor (IR.ClassElement.denote ctx.realm ⟨x,k.member tree name⟩) =
      followed (effect δ k tree (name.denote ctx.realm) (if w.isSome then ctor else proto) false)
        (fun answer => success (.ofMethod answer)) := by
  obtain ⟨ts,ρ,rfl⟩ := h.site
  obtain ⟨_,args,check⟩ := h.method.body
  exact (h.method.shape.classMethod (δ := δ) (cfg := ctx.cfg) h.method.operands
    h.keyword args check other).2.2 flags proto ctor

/-- The selected constructor is necessarily an ordinary MethodDefinition.
DefineMethod uses the explicit superclass constructor as the function
prototype. Its name is set from the class, not the property key. -/
theorem choose (valid : validClassElement x = true)
    (selected : classElementKind x = .constructorMethod)
    (δ : Dispatch) (className : Key ⊕ PrivateName) (proto parent : ObjectId) :
    let tree := p.tree (strict ctx).cfg k core (sitePath w path)
    ClassAudit.choose δ ctx.realm className proto parent
        (some (IR.ClassElement.denote ctx.realm ⟨x,k.member tree name⟩)) =
      followed (MethodDefinitionAudit.constructorMethod δ tree (name.denote ctx.realm) proto parent)
        fun info =>
      followed (run δ (makeClassConstructor info.closure)) fun _ =>
      followed (run δ (setFunctionName info.closure className)) fun _ =>
      success info.closure := by
  obtain ⟨rfl,rfl⟩ := h.ordinary valid selected
  exact constructor_choice _ _ _ _ _ _ _

end Placement
end Ecma262.Runtime.ExpressionCoverage.Classes.Methods
