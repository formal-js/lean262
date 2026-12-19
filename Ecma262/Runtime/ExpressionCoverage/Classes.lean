module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Compiler
public import Ecma262.Runtime.ExpressionCoverage.Classes.Empty

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes
open Grammar ScriptSyntax SourceCode LoopAudit
open StatementAudit (Called)
open DeclarationAudit (childrenAt children_cons children_nil terminal)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {ctx : Context} {n root : Node} {xs : List Node} {ts : Stream} {ρ : Env}
    {entry : Entry} {features : Features} {src : Source}
    {path : List Nat} {tailPos : Bool} {ps : List Piece}

def binding (x : Node) := Grammar.Classes.child x .BindingIdentifier >>= identifierStringValue

/-- A ClassExpression is not a tail call. The class itself introduces
strict mode, even when its containing expression is in sloppy code. -/
theorem assemble (parts : childrenAt ctx.realm ctx.opts (strict ctx).cfg path 0 xs = .ok ps) :
    compile ctx.realm ctx.opts (.production .ClassExpression ts ρ xs) path ctx.cfg tailPos =
      classPiece ctx.realm (strict ctx).cfg (.production .ClassExpression ts ρ xs) path .ClassExpression ps := by
  have off (i : Nat) : Tail.child .ClassExpression xs i = false := by
    simp [Tail.child]
    split <;> rfl
  apply ClassAudit.compile_at .ClassExpression (by decide) (by decide) trivial
  simp only [pieces,off,Bool.and_false,show (NT.ClassExpression == .IfStatement) = false from rfl,
    Bool.false_eq_true,ite_false]
  exact parts

def Tails (ctx : Context) (n : Node) :=
  ∀ ts ρ xs, Node.production .ClassTail ts ρ xs ∈ n.children →
    Site ctx n (.production .ClassTail ts ρ xs) → ∀ path,
    ∃ base es, compile ctx.realm ctx.opts (.production .ClassTail ts ρ xs) path (strict ctx).cfg false =
      .ok (.classTail base es) ∧ classElements (.production .ClassTail ts ρ xs) = es.map IR.ClassElement.node

theorem Ready.tails (h : Ready ctx n) : Tails ctx n :=
  fun _ _ _ mem s => tail s h.toChildren (h.checked _ _ _ mem s.generated)

theorem empty_tails (noBase : n.contains .ClassHeritage = false)
    (noBody : n.contains .ClassBody = false) : Tails ctx n := by
  intro ts ρ xs mem s path
  have valid := empty_checked (ctx := ctx) noBody _ _ _ mem s.generated
  rcases StatementAudit.Classes.tail s.generated with empty|plain|baseOnly|both
  · cases empty with | word a =>
    cases a with | word z =>
    cases z
    refine ⟨none,[],?_,rfl⟩
    rw [StatementAudit.Classes.assemble (nt := .ClassTail) (cfg := (strict ctx).cfg) (by decide) valid
      (children_cons terminal (children_cons terminal children_nil))]
    rfl
  · cases plain with | word a =>
    cases a with | call inner _ =>
    exact False.elim (Bool.noConfusion (noBody.symm.trans
      ((s.child (.tail _ (.head _)) inner).loc.position.contains rfl)))
  · cases baseOnly with | call base _ =>
    exact False.elim (Bool.noConfusion (noBase.symm.trans
      ((s.child (.head _) base).loc.position.contains rfl)))
  · cases both with | call base _ =>
    exact False.elim (Bool.noConfusion (noBase.symm.trans
      ((s.child (.head _) base).loc.position.contains rfl)))

private abbrev siteNode (_ : Input ctx .ClassExpression n) := n

/-- At every location the compiler emits the class expression with precisely
its internal binding (if any). Its inferred-name hook is installed only
for the anonymous form. The source, constructor and nonconstructor order
match the class syntax-directed operations. -/
theorem translation (p : Input ctx .ClassExpression n) (ready : Tails ctx n)
    (path : List Nat) (tailPos : Bool) :
    ∃ h es, let code := classExpression (sourceText n.span) h es (.ofConfig (strict ctx).cfg) (binding n)
      compile ctx.realm ctx.opts n path ctx.cfg tailPos = .ok (.expr code) ∧
      ClassAudit.Corresponds (ClassAudit.syntaxTree ctx.realm ctx.cfg n h es) n ∧
      code.isAnonymousFunctionDefinition = (Grammar.Classes.child n .BindingIdentifier).isNone ∧
      Metadata ctx n code := by
  obtain ⟨ts,ρ,xs,eq⟩ := p.shape
  rw [eq] at p ready
  rcases layout p with anon|named
  · cases anon with | word _ more =>
    cases more with | call gen z =>
    cases z
    rw [eq]
    have sub := site p (.tail _ (.head _)) gen
    obtain ⟨base,es,done,same⟩ := ready _ _ _ (.tail _ (.head _)) sub (1::path)
    refine ⟨base,es,?_,?_,rfl,⟨rfl,rfl,rfl⟩⟩
    · rw [assemble (children_cons terminal (children_cons done children_nil))]
      rfl
    · apply ClassAudit.corresponds (n := none)
      simp only [ClassAudit.kw,ClassAudit.bindingPiece,List.cons_append,List.nil_append,List.flatMap_cons,
        ClassAudit.project,List.flatMap_nil,List.append_nil,List.nil_append,← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]
  · cases named with | word _ more =>
    cases more with | call _ next =>
    cases next with | call gen z =>
    cases z
    obtain ⟨id,decoded,idPart⟩ := name p (.tail _ (.head _)) (1::path)
    have sub := site p (.tail _ (.tail _ (.head _))) gen
    obtain ⟨base,es,done,same⟩ := ready _ _ _ (.tail _ (.tail _ (.head _))) sub (2::path)
    have read : binding n = some id := by rw [eq]; exact decoded
    rw [read,eq]
    refine ⟨base,es,?_,?_,rfl,⟨rfl,rfl,rfl⟩⟩
    · rw [assemble (children_cons terminal (children_cons idPart (children_cons done children_nil)))]
      rfl
    · apply ClassAudit.corresponds (n := some id)
      simp only [ClassAudit.kw,ClassAudit.bindingPiece,List.cons_append,List.nil_append,List.flatMap_cons,
        ClassAudit.project,List.flatMap_nil,List.append_nil,List.nil_append,← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]

theorem of_tails (p : Input ctx .ClassExpression n) (h : Tails ctx n) : Typed ctx n := by
  intro path tailPos
  obtain ⟨_,_,compiled,_,_,metadata⟩ := translation p h path tailPos
  exact ⟨_,compiled,metadata⟩

theorem typed (p : Input ctx .ClassExpression n) (ready : Ready ctx n) : Typed ctx n :=
  of_tails p ready.tails

theorem of_accepted (ok : CheckedTree entry features src root) (loc : Within root n)
    (h : Children ctx n) (p : Input ctx .ClassExpression n) : Typed ctx n :=
  typed p ⟨h,checked_at_site ok loc⟩

theorem plain (p : Input ctx .ClassExpression n) (noBase : n.contains .ClassHeritage = false)
    (noElements : n.contains .ClassElement = false) : Typed ctx n :=
  typed p ⟨plain_children noBase noElements,plain_checked noElements⟩

theorem empty (p : Input ctx .ClassExpression n) (noBase : n.contains .ClassHeritage = false)
    (noBody : n.contains .ClassBody = false) : Typed ctx n :=
  of_tails p (empty_tails noBase noBody)

theorem simple (ok : CheckedTree entry features src root) (loc : Within root n)
    (p : Input ctx .ClassExpression n) (noBase : n.contains .ClassHeritage = false)
    (noMethods : n.contains .MethodDefinition = false)
    (noFields : n.contains .FieldDefinition = false)
    (noBlocks : n.contains .ClassStaticBlock = false) : Typed ctx n :=
  of_accepted ok loc (simple_children noBase noMethods noFields noBlocks) p

theorem no_members (noMethods : n.contains .MethodDefinition = false)
    (noFields : n.contains .FieldDefinition = false)
    (noBlocks : n.contains .ClassStaticBlock = false) : NoMembers n := by
  intro k mem
  simp only [memberKinds,StatementAudit.Classes.elementKinds,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> assumption

/-- Includes arbitrary semicolon sequences. No source acceptance or
separate class-body checks are required in this branch. -/
theorem leaf (p : Input ctx .ClassExpression n) (noBase : n.contains .ClassHeritage = false)
    (noMethods : n.contains .MethodDefinition = false)
    (noFields : n.contains .FieldDefinition = false)
    (noBlocks : n.contains .ClassStaticBlock = false) : Typed ctx n :=
  typed p ⟨simple_children noBase noMethods noFields noBlocks,
    checked_semicolons (no_members noMethods noFields noBlocks)⟩

/-- A heritage expression inherits strictness from the class, independent
of the surrounding expression's mode. The induction hypothesis is used
at the actual, strictly smaller LeftHandSideExpression. -/
theorem derived (p : Input ctx .ClassExpression n) (ih : Smaller (strict ctx) n)
    (absent : NoMembers n) : Typed ctx n := by
  refine typed p ⟨⟨?_,?_⟩,checked_semicolons absent⟩
  · intro _ _ _ _ x _ below sub
    exact (ih x below).typed (by decide) (by decide) sub
  · intro _ _ _ _ _ _ loc k m sub
    obtain ⟨_,_,_,rfl⟩ := sub.shape
    exact False.elim (Bool.noConfusion ((absent k m).symm.trans (loc.position.contains rfl)))

/-- Inspect just the direct ClassTail. A class used as the heritage can
itself contain a body with arbitrary elements. -/
def Bodyless (n : Node) :=
  ∀ t ∈ n.children, t.symbol = some .ClassTail → Grammar.Classes.child t .ClassBody = none

theorem bodyless (p : Input ctx .ClassExpression n) (bases : Heritage ctx n) (bare : Bodyless n) :
    Typed ctx n := by
  apply of_tails p
  intro ts ρ xs mem s path
  have off := bare _ mem rfl
  have valid : validClassTail (.production .ClassTail ts ρ xs) = true := by
    simp only [validClassTail,off]
  rcases StatementAudit.Classes.tail s.generated with empty|plain|baseOnly|both
  · cases empty with | word a =>
    cases a with | word z =>
    cases z
    refine ⟨none,[],?_,rfl⟩
    rw [StatementAudit.Classes.assemble (nt := .ClassTail) (cfg := (strict ctx).cfg) (by decide) valid
      (children_cons terminal (children_cons terminal children_nil))]
    rfl
  · cases plain with | word a =>
    cases a with | call _ rest =>
    cases rest with | word z =>
    cases z
    contradiction
  · cases baseOnly with | call gen a =>
    cases a with | word rest =>
    cases rest with | word z =>
    cases z
    obtain ⟨e,done⟩ := heritage (s.child (.head _) gen) bases (0::path)
    refine ⟨some e.code,[],?_,rfl⟩
    rw [StatementAudit.Classes.assemble (nt := .ClassTail) (cfg := (strict ctx).cfg) (by decide) valid
      (children_cons done (children_cons terminal (children_cons terminal children_nil)))]
    rfl
  · cases both with | call _ a =>
    cases a with | word rest =>
    cases rest with | call _ last =>
    cases last with | word z =>
    cases z
    contradiction

end Ecma262.Runtime.ExpressionCoverage.Classes
