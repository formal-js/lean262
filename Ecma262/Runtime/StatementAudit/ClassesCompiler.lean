module

public import Ecma262.Runtime.StatementAudit.ClassesReady

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Classes
open Grammar ScriptSyntax
open LoopAudit (compile pieces)
open DeclarationAudit (childrenAt children_cons children_nil terminal)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {n x y : Node} {cfg : Config} {ps : List Piece}
    {nt : NT} {ts us vs : Stream} {ρ σ τ : Env} {xs ys : List Node} {path : List Nat}

theorem assemble (kind : nt ∈ NT.ClassDeclaration :: levels)
    (valid : ClassAudit.Checked cfg nt (.production nt ts ρ xs))
    (children : childrenAt r opts (ClassAudit.strictFor nt cfg) path 0 xs = .ok ps) :
    compile r opts (.production nt ts ρ xs) path cfg false =
      classPiece r (ClassAudit.strictFor nt cfg) (.production nt ts ρ xs) path nt ps := by
  have choices : nt = .ClassDeclaration ∨ nt = .ClassTail ∨ nt = .ClassHeritage ∨
      nt = .ClassBody ∨ nt = .ClassElementList := by simpa [levels] using kind
  have sym : nt ∈ ClassAudit.symbols := by rcases choices with rfl|rfl|rfl|rfl|rfl <;> decide
  have ordinary : nt ≠ .ClassElementName := by rcases choices with rfl|rfl|rfl|rfl|rfl <;> decide
  have noIf : (nt == .IfStatement) = false := by rcases choices with rfl|rfl|rfl|rfl|rfl <;> rfl
  apply ClassAudit.compile_at nt sym ordinary valid
  simp only [pieces,Bool.false_and,Bool.and_false,noIf,Bool.false_eq_true,ite_false]
  exact children

def ListCompiled (r : Realm) (opts : Options) (n x : Node) (path : List Nat) :=
  ∃ es, compile r opts x path (strict r n) false = .ok (.elements es) ∧
    classElements x = es.map IR.ClassElement.node

private theorem element (ready : Below r opts n (.production .ClassElement ts ρ xs) path) :
    ListCompiled r opts n (.production .ClassElement ts ρ xs) path := by
  obtain ⟨m,eq⟩ := ready.current
  exact ⟨_,eq,rfl⟩

theorem list_compiled {ts : Stream} {ρ : Env} {xs : List Node} {path : List Nat}
    (syntaxOK : Called (base r) (.production .ClassElementList ts ρ xs))
    (ready : Below r opts n (.production .ClassElementList ts ρ xs) path) :
    ListCompiled r opts n (.production .ClassElementList ts ρ xs) path := by
  rcases elements syntaxOK with one|more
  · cases one with | call _ z =>
    cases z
    obtain ⟨es,child,same⟩ := element (ready.child (i := 0) (by decide) rfl)
    refine ⟨es,?_,?_⟩
    · rw [assemble (nt := .ClassElementList) (cfg := strict r n) (by decide) trivial (children_cons child children_nil)]
      rfl
    · rw [← same]
      rfl
  · cases more with | call previous next =>
    cases next with | call _ z =>
    cases z
    obtain ⟨a,first,left⟩ := list_compiled previous (ready.child (i := 0) (by decide) rfl)
    obtain ⟨b,last,right⟩ := element (ready.child (i := 1) (by decide) rfl)
    refine ⟨a ++ b,?_,?_⟩
    · rw [assemble (nt := .ClassElementList) (cfg := strict r n) (by decide) trivial (children_cons first (children_cons last children_nil))]
      rfl
    · rw [List.map_append,← left,← right]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil]
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem body_compiled (syntaxOK : Called (base r) (.production .ClassBody ts ρ xs))
    (ready : Below r opts n (.production .ClassBody ts ρ xs) path) :
    ListCompiled r opts n (.production .ClassBody ts ρ xs) path := by
  cases body syntaxOK with | call list z =>
  cases z
  obtain ⟨es,child,same⟩ := list_compiled list (ready.child (i := 0) (by decide) rfl)
  refine ⟨es,?_,?_⟩
  · rw [assemble (nt := .ClassBody) (cfg := strict r n) (by decide) trivial (children_cons child children_nil)]
    rfl
  · rw [← same]
    simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
      List.flatten_nil,List.append_nil]

theorem heritage_compiled (syntaxOK : Called (base r) (.production .ClassHeritage ts ρ xs))
    (ready : Below r opts n (.production .ClassHeritage ts ρ xs) path) :
    ∃ e, compile r opts (.production .ClassHeritage ts ρ xs) path (strict r n) false = .ok (.expr e) := by
  cases heritage syntaxOK with | word more =>
  cases more with | call _ z =>
  cases z
  obtain ⟨e,expr⟩ := ready.current _ rfl rfl
  refine ⟨e,?_⟩
  rw [assemble (nt := .ClassHeritage) (cfg := strict r n) (by decide) trivial (children_cons terminal (children_cons expr children_nil))]
  rfl

theorem tail_compiled (syntaxOK : Called (base r) (.production .ClassTail ts ρ xs))
    (ready : Below r opts n (.production .ClassTail ts ρ xs) path)
    (valid : validClassTail (.production .ClassTail ts ρ xs) = true) :
    ∃ heritage es, compile r opts (.production .ClassTail ts ρ xs) path (strict r n) false =
      .ok (.classTail heritage es) ∧
      classElements (.production .ClassTail ts ρ xs) = es.map IR.ClassElement.node := by
  rcases tail syntaxOK with empty|plain|baseOnly|both
  · cases empty with | word a =>
    cases a with | word z =>
    cases z
    refine ⟨none,[],?_,rfl⟩
    rw [assemble (nt := .ClassTail) (cfg := strict r n) (by decide) valid
      (children_cons terminal (children_cons terminal children_nil))]
    rfl
  · cases plain with | word a =>
    cases a with | call inner b =>
    cases b with | word z =>
    cases z
    obtain ⟨es,children,same⟩ := body_compiled inner (ready.child (i := 1) (by decide) rfl)
    refine ⟨none,es,?_,?_⟩
    · rw [assemble (nt := .ClassTail) (cfg := strict r n) (by decide) valid
        (children_cons terminal (children_cons children (children_cons terminal children_nil)))]
      rfl
    · rw [← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]
  · cases baseOnly with | call before a =>
    cases a with | word b =>
    cases b with | word z =>
    cases z
    obtain ⟨expr,child⟩ := heritage_compiled before (ready.child (i := 0) (by decide) rfl)
    refine ⟨some expr.code,[],?_,rfl⟩
    rw [assemble (nt := .ClassTail) (cfg := strict r n) (by decide) valid
      (children_cons child (children_cons terminal (children_cons terminal children_nil)))]
    rfl
  · cases both with | call before a =>
    cases a with | word next =>
    cases next with | call inner b =>
    cases b with | word z =>
    cases z
    obtain ⟨expr,child⟩ := heritage_compiled before (ready.child (i := 0) (by decide) rfl)
    obtain ⟨es,children,same⟩ := body_compiled inner (ready.child (i := 2) (by decide) rfl)
    refine ⟨some expr.code,es,?_,?_⟩
    · rw [assemble (nt := .ClassTail) (cfg := strict r n) (by decide) valid
        (children_cons child (children_cons terminal
          (children_cons children (children_cons terminal children_nil))))]
      rfl
    · rw [← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]

end Ecma262.Runtime.StatementAudit.Classes
