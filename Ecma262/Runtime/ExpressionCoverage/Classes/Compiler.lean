module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Grammar

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes
open Grammar ScriptSyntax LoopAudit
open StatementAudit.Classes (assemble)
open StatementAudit.Bindings (Retained)
open DeclarationAudit (childrenAt children_cons children_nil terminal)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {n x : Node} {k : NT} {xs : List Node}
    {ts : Stream} {ρ : Env} {path : List Nat} {ps : List Piece}

theorem Site.member (s : Site ctx n (.production .ClassElement ts ρ xs)) (h : Children ctx n)
    (mem : x ∈ xs) (gen : Retained ctx.grammar k x) (kind : k ∈ memberKinds) (path : List Nat) :
    ∃ m, compile ctx.realm ctx.opts x path (strict ctx).cfg false = .ok (.member m) := by
  exact h.member _ s.loc rfl s.direct _ mem (s.loc.position.child mem) k kind
    ⟨gen,s.valid.child mem (fun _ => rfl)⟩ path

theorem element_compiler (parts : childrenAt ctx.realm ctx.opts (strict ctx).cfg path 0 xs = .ok ps) :
    compile ctx.realm ctx.opts (.production .ClassElement ts ρ xs) path (strict ctx).cfg false =
      classPiece ctx.realm (strict ctx).cfg (.production .ClassElement ts ρ xs) path .ClassElement ps := by
  apply ClassAudit.compile_at .ClassElement (by decide) (by decide) trivial
  simp only [pieces,Bool.false_and,Bool.and_false,show (NT.ClassElement == .IfStatement) = false from rfl,
    Bool.false_eq_true,ite_false]
  exact parts

def Compiled (ctx : Context) (x : Node) (path : List Nat) :=
  ∃ es, compile ctx.realm ctx.opts x path (strict ctx).cfg false = .ok (.elements es) ∧
    classElements x = es.map IR.ClassElement.node

theorem element (s : Site ctx n (.production .ClassElement ts ρ xs))
    (h : Children ctx n) (path : List Nat) :
    Compiled ctx (.production .ClassElement ts ρ xs) path := by
  obtain ⟨r,mem,fit⟩ := row (retained s.generated) (.inr rfl)
  change r ∈ [_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases fit with | call gen z =>
    cases z
    obtain ⟨m,done⟩ := s.member h (by simp) gen (by decide) (0::path)
    refine ⟨[⟨_,m⟩],?_,rfl⟩
    rw [element_compiler (children_cons done children_nil)]
    rfl
  · cases fit with | word _ rest =>
    cases rest with | call gen z =>
    cases z
    obtain ⟨m,done⟩ := s.member h (by simp) gen (by decide) (1::path)
    refine ⟨[⟨_,m⟩],?_,rfl⟩
    rw [element_compiler (children_cons terminal (children_cons done children_nil))]
    rfl
  · cases fit with | call gen rest =>
    cases rest with | word _ z =>
    cases z
    obtain ⟨m,done⟩ := s.member h (by simp) gen (by decide) (0::path)
    refine ⟨[⟨_,m⟩],?_,rfl⟩
    rw [element_compiler (children_cons done (children_cons terminal children_nil))]
    rfl
  · cases fit with | word _ rest =>
    cases rest with | call gen last =>
    cases last with | word _ z =>
    cases z
    obtain ⟨m,done⟩ := s.member h (by simp) gen (by decide) (1::path)
    refine ⟨[⟨_,m⟩],?_,rfl⟩
    rw [element_compiler (children_cons terminal
      (children_cons done (children_cons terminal children_nil)))]
    rfl
  · cases fit with | call gen z =>
    cases z
    obtain ⟨m,done⟩ := s.member h (by simp) gen (by decide) (0::path)
    refine ⟨[⟨_,m⟩],?_,rfl⟩
    rw [element_compiler (children_cons done children_nil)]
    rfl
  · cases fit with | word spelling z =>
    cases z
    refine ⟨[⟨_,.empty⟩],?_,rfl⟩
    rw [element_compiler (children_cons terminal children_nil),spelling]
    rfl

theorem elements {ctx : Context} {n : Node} {ts : Stream} {ρ : Env} {xs : List Node}
    (s : Site ctx n (.production .ClassElementList ts ρ xs)) (h : Children ctx n) (path : List Nat) :
    Compiled ctx (.production .ClassElementList ts ρ xs) path := by
  rcases StatementAudit.Classes.elements s.generated with one|more
  · cases one with | call gen z =>
    cases z
    obtain ⟨es,done,same⟩ := element (s.child (.head _) gen) h (0::path)
    refine ⟨es,?_,?_⟩
    · rw [assemble (nt := .ClassElementList) (cfg := (strict ctx).cfg) (by decide) trivial
        (children_cons done children_nil)]
      rfl
    · rw [← same]
      rfl
  · cases more with | call previous next =>
    cases next with | call gen z =>
    cases z
    obtain ⟨a,first,left⟩ := elements (s.child (.head _) previous) h (0::path)
    obtain ⟨b,last,right⟩ := element (s.child (.tail _ (.head _)) gen) h (1::path)
    refine ⟨a ++ b,?_,?_⟩
    · rw [assemble (nt := .ClassElementList) (cfg := (strict ctx).cfg) (by decide) trivial
        (children_cons first (children_cons last children_nil))]
      rfl
    · rw [List.map_append,← left,← right]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil]
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

theorem body (s : Site ctx n (.production .ClassBody ts ρ xs)) (h : Children ctx n) (path : List Nat) :
    Compiled ctx (.production .ClassBody ts ρ xs) path := by
  cases StatementAudit.Classes.body s.generated with | call gen z =>
  cases z
  obtain ⟨es,done,same⟩ := elements (s.child (.head _) gen) h (0::path)
  refine ⟨es,?_,?_⟩
  · rw [assemble (nt := .ClassBody) (cfg := (strict ctx).cfg) (by decide) trivial
      (children_cons done children_nil)]
    rfl
  · rw [← same]
    simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
      List.flatten_nil,List.append_nil]

theorem heritage (s : Site ctx n (.production .ClassHeritage ts ρ xs))
    (h : Heritage ctx n) (path : List Nat) :
    ∃ e, compile ctx.realm ctx.opts (.production .ClassHeritage ts ρ xs) path (strict ctx).cfg false =
      .ok (.expr e) := by
  cases StatementAudit.Classes.heritage s.generated with | word more =>
  cases more with | call gen z =>
  cases z
  have sub := s.child (.tail _ (.head _)) gen
  obtain ⟨e,done,_⟩ := h _ s.loc rfl s.direct _ (.tail _ (.head _)) sub.loc sub.input (1::path) false
  refine ⟨e,?_⟩
  rw [assemble (r := ctx.realm) (opts := ctx.opts) (nt := .ClassHeritage) (cfg := (strict ctx).cfg) (by decide) trivial
    (children_cons terminal (children_cons done children_nil))]
  rfl


theorem tail (s : Site ctx n (.production .ClassTail ts ρ xs)) (h : Children ctx n)
    (valid : validClassTail (.production .ClassTail ts ρ xs) = true) (path : List Nat) :
    ∃ base es, compile ctx.realm ctx.opts (.production .ClassTail ts ρ xs) path (strict ctx).cfg false =
      .ok (.classTail base es) ∧ classElements (.production .ClassTail ts ρ xs) = es.map IR.ClassElement.node := by
  rcases StatementAudit.Classes.tail s.generated with empty|plain|baseOnly|both
  · cases empty with | word a =>
    cases a with | word z =>
    cases z
    refine ⟨none,[],?_,rfl⟩
    rw [assemble (nt := .ClassTail) (cfg := (strict ctx).cfg) (by decide) valid
      (children_cons terminal (children_cons terminal children_nil))]
    rfl
  · cases plain with | word a =>
    cases a with | call inner b =>
    cases b with | word z =>
    cases z
    obtain ⟨es,children,same⟩ := body (s.child (.tail _ (.head _)) inner) h (1::path)
    refine ⟨none,es,?_,?_⟩
    · rw [assemble (nt := .ClassTail) (cfg := (strict ctx).cfg) (by decide) valid
        (children_cons terminal (children_cons children (children_cons terminal children_nil)))]
      rfl
    · rw [← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]
  · cases baseOnly with | call before a =>
    cases a with | word b =>
    cases b with | word z =>
    cases z
    obtain ⟨expr,child⟩ := heritage (s.child (.head _) before) h.heritage (0::path)
    refine ⟨some expr.code,[],?_,rfl⟩
    rw [assemble (nt := .ClassTail) (cfg := (strict ctx).cfg) (by decide) valid
      (children_cons child (children_cons terminal (children_cons terminal children_nil)))]
    rfl
  · cases both with | call before a =>
    cases a with | word next =>
    cases next with | call inner b =>
    cases b with | word z =>
    cases z
    obtain ⟨expr,child⟩ := heritage (s.child (.head _) before) h.heritage (0::path)
    obtain ⟨es,children,same⟩ := body (s.child (.tail _ (.tail _ (.head _))) inner) h (2::path)
    refine ⟨some expr.code,es,?_,?_⟩
    · rw [assemble (nt := .ClassTail) (cfg := (strict ctx).cfg) (by decide) valid
        (children_cons child (children_cons terminal
          (children_cons children (children_cons terminal children_nil))))]
      rfl
    · rw [← same]
      simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.nil_append]

end Ecma262.Runtime.ExpressionCoverage.Classes
