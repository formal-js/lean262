module

public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Sites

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

theorem variableList (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n)
    (a : At r opts n path .VariableDeclarationList (.production .VariableDeclarationList ts ρ xs)) :
    Solved r opts n path legacy .VariableDeclarationList (.production .VariableDeclarationList ts ρ xs) := by
  obtain ⟨items,entries,scope⟩ := Bindings.compileEntries (v := true) ok a.input.generated
    (a.visit ok clean) (by intro h; contradiction)
  obtain ⟨ds,eq,correct⟩ := scope rfl
  refine ⟨_,entries.compiled,.variables (vs:=ds) eq ?_⟩
  rw [correct]
  simp [ScriptSyntax.variables,DeclarationAudit.names,List.flatMap_map,IR.VarDecl.names]

theorem initItem (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (a : At r opts n path .Initializer (.production .Initializer ts ρ xs)) :
    Solved r opts n path legacy .Initializer (.production .Initializer ts ρ xs) := by
  obtain ⟨e,done⟩ := Bindings.initializer a.input.generated (a.visit ok clean)
  exact ⟨_,done,.init⟩

theorem lexicalItem (ok : Accepted .script (sourceFeatures r opts) src n)
    (clean : Supply r opts n) (a : At r opts n path .LexicalDeclaration (.production .LexicalDeclaration ts ρ xs))
    (no : StatementErrors.containsUsing (.production .LexicalDeclaration ts ρ xs) = false) :
    Solved r opts n path legacy .LexicalDeclaration (.production .LexicalDeclaration ts ρ xs) := by
  obtain ⟨kind,x,us,σ,ys,semi,rfl,normal,shape,p⟩ := Bindings.lexical_shape a.input.generated no
  have site := a.visit ok clean
  let list := Node.production .BindingList us σ ys
  let decl := Node.production .LexicalDeclaration ts ρ [x,list,.terminal semi]
  have valid : StatementErrors.checkLexical decl = .ok () :=
    site.checked ok (k := .LexicalDeclaration) rfl (by decide)
  obtain ⟨items,entries,_⟩ := Bindings.compileEntries (v := false) ok p (site.down (i := 1) (by decide) rfl)
    (Bindings.lexical_known shape normal valid)
  have same : DeclarationAudit.tree kind ts ρ ρ x list semi = decl := by
    cases kind <;> first | rfl | contradiction
  have guard := DeclarationAudit.local_guard (span := ts) (ρ := ρ) (semi := semi) (nested := ρ)
    (r := r) (opts := opts) (cfg := config r (base r) n) shape entries.attributes
  change DeclarationAudit.localCheck _ _ _ (DeclarationAudit.tree kind ts ρ ρ x list semi) = _ at guard
  rw [same] at guard
  have good : DeclarationAudit.accepted kind items = true := by
    have checked : DeclarationAudit.localCheck r opts (config r (base r) n) decl = .ok () := valid
    rw [checked] at guard
    split at guard <;> first | assumption | contradiction
  have bound := (DeclarationAudit.lexical_names (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape entries.attributes).1
  rw [same] at bound
  have indexed : DeclarationAudit.Entries r opts (config r (base r) n)
      (DeclarationAudit.listPath kind path) false list items := by
    rw [DeclarationAudit.listPath,normal]; exact entries
  have run := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := ρ)
    (semi := semi) shape indexed
  rw [good,same] at run
  refine ⟨_,run,.lexical ?_⟩
  simpa [DeclarationAudit.lexicalBody,Function.comp_def] using bound

end Ecma262.Runtime.StatementAudit.ForLoops
