module

public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Classic
public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Binding

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar ASI ScriptSyntax SourceCode LoopAudit
open SourceAgreement.Localization Layouts
open ExpressionCoverage (Input Within core core_typed core_down core_solved valid_script)
open Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat} {legacy : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}


open Declarations
open ExpressionCoverage.Script (Supply)

open DeclarationAudit (Head inner disposing productionNT)
variable {kind : Declarations.Kind} {semi vs : Grammar.Stream} {τ : Env} {zs : List Node}

private theorem resourceKnown (shape : Head kind x) (resource : disposing kind = true)
    (checked : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [DeclarationAudit.inner kind us σ x (.production .BindingList vs τ zs) semi]) = .ok ()) :
    Bindings.Known false (.production .BindingList vs τ zs) := by
  intro _
  let list := Node.production .BindingList vs τ zs
  let decl := DeclarationAudit.inner kind us σ x list semi
  change StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ [decl]) = _ at checked
  have eq : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ [decl]) = (do
      unless StatementErrors.validLexicalNames (← boundNames list) do throw .syntaxError
      if (← isConstantDeclaration decl) && StatementErrors.missingInitializer list then
        throw .syntaxError) := by
    unfold decl list
    cases shape <;> first | rfl | contradiction
  rw [eq] at checked
  cases names : boundNames list with
  | ok ns => exact ⟨ns,rfl⟩
  | error => rw [names] at checked; contradiction

theorem resourceItem (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n)
    (shape : Head kind x) (resource : disposing kind = true)
    (a : At r opts n path .LexicalDeclaration (.production .LexicalDeclaration ts ρ
      [DeclarationAudit.inner kind us σ x (.production .BindingList vs τ zs) semi]))
    (child : Retained (base r) (productionNT kind)
      (DeclarationAudit.inner kind us σ x (.production .BindingList vs τ zs) semi))
    (p : Retained (base r) .BindingList (.production .BindingList vs τ zs)) :
    Solved r opts n path legacy .LexicalDeclaration (.production .LexicalDeclaration ts ρ
      [DeclarationAudit.inner kind us σ x (.production .BindingList vs τ zs) semi]) := by
  let list := Node.production .BindingList vs τ zs
  let decl := Node.production .LexicalDeclaration ts ρ [DeclarationAudit.inner kind us σ x list semi]
  have valid : StatementErrors.checkLexical decl = .ok () :=
    (a.visit ok clean).checked ok (k := .LexicalDeclaration) rfl (by decide)
  have sub := a.down (i := 0) (by decide) rfl child
  have level := sub.down (i := 1) (by cases kind <;> first | decide | contradiction) rfl p
  obtain ⟨items,entries,_⟩ := Bindings.compileEntries (v := false) ok p
    (level.visit ok clean) (resourceKnown shape resource valid)
  have indexed : DeclarationAudit.Entries r opts (config r (base r) n)
      (DeclarationAudit.listPath kind path) false list items := by
    rw [DeclarationAudit.listPath,resource];exact entries
  have guard := DeclarationAudit.local_guard (span := us) (ρ := ρ) (semi := semi) (nested := σ)
    (r := r) (opts := opts) (cfg := config r (base r) n) shape entries.attributes
  have checked : DeclarationAudit.localCheck r opts (config r (base r) n)
      (DeclarationAudit.tree kind us ρ σ x list semi) = .ok () := by
    rw [DeclarationAudit.tree,resource]
    exact valid
  have good : DeclarationAudit.accepted kind items = true := by
    rw [checked] at guard
    split at guard <;> first | assumption | contradiction
  have names := (DeclarationAudit.lexical_names (span := us) (ρ := ρ) (nested := σ)
    (semi := semi) shape entries.attributes).1
  have run := DeclarationAudit.compile_lexical (span := us) (ρ := ρ) (nested := σ)
    (semi := semi) shape indexed
  rw [good,DeclarationAudit.tree,resource] at run
  rw [DeclarationAudit.tree,resource] at names
  refine ⟨.body (DeclarationAudit.lexicalBody (scriptIsStrict n) kind items),?_,.lexical ?_⟩
  · exact run
  · simp [DeclarationAudit.lexicalBody,Function.comp_def]
    exact names

private theorem restoreHead (h : Head .asyncResource x) (mask : List Bool) :
    Head .asyncResource (restoreSpans mask x) := by
  cases h with
  | asyncResource a u =>
    rw [LegacyAudit.production]
    exact .asyncResource a u

private theorem notCovered (p : Row c [.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead args,
      .call .BindingList params,.word [59]] xs)
    (valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [.production .AwaitUsingDeclaration us σ xs]) = .ok ()) : False := by
  cases p with
  | call _ tail =>
    cases tail with
    | call _ tail =>
      cases tail with
      | word _ last =>
        cases last
        exact nomatch valid

private theorem awaitForm (p : Retained c .AwaitUsingDeclaration (.production .AwaitUsingDeclaration us σ xs))
    (valid : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [.production .AwaitUsingDeclaration us σ xs]) = .ok ()) :
    ∃ head vs τ zs semi, xs = [head,.production .BindingList vs τ zs,.terminal semi] ∧
      Head .asyncResource head ∧ Retained c .BindingList (.production .BindingList vs τ zs) := by
  generalize he : Node.production .AwaitUsingDeclaration us σ xs = z at p
  cases p with
  | make lic step marks =>
    obtain ⟨row,m,h⟩ := layout rfl lic
    cases List.mem_singleton.mp m
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at he
      cases he
      exact (notCovered (Bindings.project h (unchanged _) _) valid).elim
    | production below =>
      rw [LegacyAudit.production] at he
      cases he
      exact (notCovered (Bindings.project h below _) valid).elim
    | awaitUsing cover _ parse rest =>
      rw [LegacyAudit.production] at he
      cases he
      cases h with
      | call _ _ more =>
        cases more with
        | call _ list more =>
          change Fits _ _ [.word [59]] _ at more
          generalize ([59] : List Nat) = semiWord at more
          cases more with
          | word _ last =>
            cases last
            have shape := restoreHead (DeclarationAudit.refined_head parse) marks
            have sub := Retained.make list rest (marks.drop (root parse).span.length)
            simp only [LegacyAudit.restored]
            cases rest <;> rw [LegacyAudit.production] at sub ⊢ <;>
              exact ⟨_,_,_,_,_,rfl,shape,sub⟩
    | assignment _ _ ctx => simp [Supplemental.assignmentContext] at ctx

/-- Account for all three productions of a lexical classic-loop header,
including both kinds of resource declaration. -/
theorem allLexical (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (a : At r opts n path .LexicalDeclaration
      (.production .LexicalDeclaration ts ρ xs)) :
    Solved r opts n path legacy .LexicalDeclaration (.production .LexicalDeclaration ts ρ xs) := by
  obtain ⟨row,m,fit⟩ := Bindings.projected a.input.generated (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases fit with
    | call _ tail =>
      cases tail with
      | call _ tail =>
        cases tail with
        | word _ last =>
          cases last
          exact lexicalItem ok clean a rfl
  · cases fit with
    | call child last =>
      cases last
      obtain ⟨_,m,sub⟩ := projected child (by decide)
      cases List.mem_singleton.mp m
      cases sub with
      | word word more =>
        cases more with
        | call p tail =>
          cases tail with
          | word _ last =>
            cases last
            exact resourceItem ok clean (.resource word) rfl a child p
  · cases fit with
    | call child last =>
      cases last
      obtain ⟨head,vs,τ,zs,semi,rfl,shape,p⟩ := awaitForm child
        (ts := ts) (ρ := ρ) ((a.visit ok clean).checked ok (k := .LexicalDeclaration) rfl (by decide))
      exact resourceItem (kind := .asyncResource) (ts := ts) (ρ := ρ)
        (vs := vs) (τ := τ) (zs := zs) (semi := semi) (x := head) ok clean shape rfl a child p

end Ecma262.Runtime.StatementAudit.ForLoops
