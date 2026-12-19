module

public import Ecma262.Runtime.ImportAudit.Declaration
public import Ecma262.Grammar.SupplementalFailure
public import Ecma262.Grammar.Classes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def importTags : List NT :=
  [.ImportDeclaration,.ImportClause,.ImportedDefaultBinding,.NameSpaceImport,.NamedImports,
   .ImportsList,.ImportSpecifier,.ImportedBinding,.BindingIdentifier,.Identifier,.ModuleExportName,
   .FromClause,.ModuleSpecifier,.WithClause,.WithEntries,.AttributeKey]

private def inImport : Atom → Bool
  | .call nt _ => importTags.contains nt
  | .token nt _ => nt == .IdentifierName || nt == .StringLiteral
  | .word _ => true
  | .opt a => inImport a
  | _ => false

private theorem closure (tag : nt ∈ importTags) (rule : r ∈ productions cfg nt) :
    r.rhs.all inImport = true := by
  have closed : (productions cfg nt).all (fun r => r.rhs.all inImport) = true := by
    simp only [importTags,List.mem_cons,List.not_mem_nil,or_false] at tag
    repeat' first | (rcases tag with rfl|tag) | subst nt | rfl
  exact List.all_eq_true.mp closed r rule

inductive Plain : Node → Prop where
  | word : Plain (.terminal t)
  | token (kind : nt = NT.IdentifierName ∨ nt = .StringLiteral) : Plain (.token nt t lex)
  | branch (tag : nt ∈ importTags) (covered : ∀ x ∈ xs, Plain x) :
      Plain (.production nt ts ρ xs)

private theorem forest (d : Derivation cfg (productions cfg) ρ atoms src rest)
    (ok : atoms.all inImport = true) : ∀ x ∈ d.forest, Plain x := by
  induction d with
  | done => simp [Derivation.forest]
  | call rule _ _ _ _ first more =>
    simp only [List.all_cons,Bool.and_eq_true,inImport,List.contains_iff_mem] at ok
    simp only [Derivation.forest,List.forall_mem_cons]
    exact ⟨.branch ok.1 (first (closure ok.1 rule)),more ok.2⟩
  | token _ _ _ ih =>
    simp only [List.all_cons,Bool.and_eq_true,inImport,Bool.or_eq_true,beq_iff_eq] at ok
    simp only [Derivation.forest,List.forall_mem_cons]
    exact ⟨.token ok.1,ih ok.2⟩
  | word _ _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [Derivation.forest,List.forall_mem_cons]
    exact ⟨.word,ih ok.2⟩
  | skip _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | take _ ih => exact ih ok
  | _ => simp [inImport] at ok

theorem pureDeclaration (rule : r ∈ productions cfg .ImportDeclaration)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    Plain (.production .ImportDeclaration span ρ d.forest) :=
  .branch (by decide) (forest d (closure (by decide) rule))

private theorem preserve (kids : RefinesChildren c xs ys)
    (ih : ∀ x ∈ xs, ∀ {y}, Refines c x y → Plain y) :
    ∀ y ∈ ys, Plain y := by
  induction xs generalizing ys with
  | nil => cases kids; simp
  | cons x xs rest =>
    cases kids with
    | cons first more =>
      simp only [List.forall_mem_cons]
      exact ⟨ih _ (.head _) first,rest more (fun x m => ih x (.tail _ m))⟩

theorem Plain.refine (plain : Plain x) (ref : Refines c x y) : Plain y := by
  induction plain generalizing y with
  | word => cases ref; exact .word
  | token kind => cases ref; exact .token kind
  | branch tag covered ih =>
    cases ref with
    | unchanged => exact .branch tag covered
    | production kids =>
      exact .branch tag (preserve kids ih)
    | assignment _ _ use =>
      simp only [importTags,List.mem_cons,List.not_mem_nil,or_false] at tag
      repeat' first | (rcases tag with rfl|tag) | subst nt
      all_goals simp [Supplemental.assignmentContext] at use
    | _ => simp [importTags] at tag

private theorem restoredChildren (nodes : List Node)
    (ok : ∀ x ∈ nodes, ∀ mask, Plain (restoreSpans mask x))
    (mask : List Bool) (rev : List Node) (prior : ∀ x ∈ rev, Plain x) :
    ∀ x ∈ ((nodes.zip (nodes.map fun x => fun m => restoreSpans m x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (mask,rev)).2.reverse, Plain x := by
  induction nodes generalizing mask rev with
  | nil => simpa using prior
  | cons x xs ih =>
    apply ih (fun y mem => ok y (.tail _ mem))
    exact List.forall_mem_cons.mpr ⟨ok _ (.head _) _,prior⟩

theorem Plain.restore (plain : Plain x) (mask : List Bool) : Plain (restoreSpans mask x) := by
  induction plain generalizing mask with
  | word => exact .word
  | token kind => exact .token kind
  | branch tag _ ih =>
    unfold restoreSpans
    rw [Node.fold,Supplemental.fold_children]
    exact .branch tag (restoredChildren _ ih mask [] (by simp))

end Ecma262.Runtime.ImportAudit
