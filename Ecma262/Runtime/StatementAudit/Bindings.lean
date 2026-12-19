module

public import Ecma262.Runtime.StatementAudit.BindingsEntries
public import Ecma262.Runtime.StatementAudit.BindingsSites

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bindings
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open DeclarationAudit (listNT entryNT Entries names)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open Declarations
open DeclarationAudit (Head disposing lexicalBody)
variable {items : BindingList} {first semi : Stream} {kind : Declarations.Kind} {τ υ : Env} {strict : Bool}

theorem lexical_known (shape : Head kind x) (normal : disposing kind = false)
    (checked : StatementErrors.checkLexical (.production .LexicalDeclaration ts ρ
      [x,.production .BindingList us σ ys,.terminal semi]) = .ok ()) :
    Known false (.production .BindingList us σ ys) := by
  intro _
  let list := Node.production .BindingList us σ ys
  let decl := Node.production .LexicalDeclaration ts ρ [x,list,.terminal semi]
  have eq : StatementErrors.checkLexical decl = (do
      unless StatementErrors.validLexicalNames (← boundNames list) do throw .syntaxError
      if (← isConstantDeclaration decl) && StatementErrors.missingInitializer list then
        throw .syntaxError) := by
    unfold decl list
    cases shape <;> first | rfl | contradiction
  change StatementErrors.checkLexical decl = _ at checked
  rw [eq] at checked
  cases bound : boundNames list with
  | ok ns => exact ⟨ns,rfl⟩
  | error => rw [bound] at checked; contradiction

theorem lexical_matches (bound : boundNames (.production .LexicalDeclaration ts ρ xs) = .ok (names items)) :
    Matches (.production .StatementListItem a τ
      [.production .Declaration b υ [.production .LexicalDeclaration ts ρ xs]])
      [lexicalBody strict kind items] := by
  let decl := Node.production .Declaration b υ [.production .LexicalDeclaration ts ρ xs]
  have facts : boundNames decl = .ok (names items) := bound
  refine ⟨⟨.decl decl (.production .LexicalDeclaration ts ρ xs),.decl decl decl⟩,rfl,?_,rfl⟩
  change namesOf [decl] = _
  simp only [namesOf,List.mapM_cons,List.mapM_nil,facts,Bind.bind,Except.bind,pure,Except.pure,
    List.flatten_cons,List.flatten_nil,List.append_nil]
  simp [StatementAudit.lexical,lexicalBody,Function.comp_def]

theorem variable_matches
    (sc : VariableNames true (.production .VariableDeclarationList us σ ys) items) :
    Matches (.production .StatementListItem a τ [.production .Statement b υ
      [.production .VariableStatement ts ρ
        [.terminal first,.production .VariableDeclarationList us σ ys,.terminal semi]]])
      [ScriptSyntax.variables strict items] := by
  obtain ⟨ds,eq,correct⟩ := sc rfl
  refine ⟨.same {variables := ds},?_,rfl,?_⟩
  · change (show Declarations.Result from do
      return .same (← scopes (.production .VariableDeclarationList us σ ys)).normal.onlyVars) = _
    rw [eq]
    rfl
  · change namesOf ds = _
    rw [correct]
    simp [StatementAudit.variables,ScriptSyntax.variables,names,List.flatMap_map,
      IR.VarDecl.names]


theorem variable_local (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .VariableStatement)
    (ready : Ready r opts n y s .VariableStatement) :
    Local r opts (config r (base r) n) y s := by
  obtain ⟨outer,τ,mid,υ,item⟩ := req.statement (by decide)
  obtain ⟨ts,ρ,xs,leaf⟩ := req.production
  have origin := req.original
  have site := start req ready
  rw [leaf] at origin site
  obtain ⟨first,us,σ,ys,semi,rfl,word,p⟩ := var_shape (retained origin)
  obtain ⟨items,entries,scope⟩ := compileEntries (v := true) ok p (site.down (i := 1) (by decide) rfl)
    (by intro h; contradiction)
  refine ⟨ScriptSyntax.variables (scriptIsStrict n) items,?_,?_,rfl,rfl,rfl⟩
  · rw [leaf,req.noTail]
    exact (DeclarationAudit.compile_var (span := ts) (ρ := ρ) (semi := semi) word entries).2
  · rw [item,leaf]
    exact variable_matches scope

theorem lexical_local (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LexicalDeclaration)
    (ready : Ready r opts n y s .LexicalDeclaration) :
    Local r opts (config r (base r) n) y s := by
  obtain ⟨⟨outer,τ,mid,υ,item⟩,no⟩ := lexical_item ok req
  obtain ⟨ts,ρ,xs,leaf⟩ := req.production
  have origin := req.original
  have site := start req ready
  rw [leaf] at origin site no
  obtain ⟨kind,x,us,σ,ys,semi,rfl,normal,shape,p⟩ := lexical_shape (retained origin) no
  let list := Node.production .BindingList us σ ys
  let decl := Node.production .LexicalDeclaration ts ρ [x,list,.terminal semi]
  have valid : StatementErrors.checkLexical decl = .ok () :=
    site.checked ok (k := .LexicalDeclaration) rfl (by decide)
  obtain ⟨items,entries,_⟩ := compileEntries (v := false) ok p (site.down (i := 1) (by decide) rfl)
    (lexical_known shape normal valid)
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
  refine ⟨lexicalBody (scriptIsStrict n) kind items,?_,?_,rfl,rfl,normal⟩
  · have indexed : Entries r opts (config r (base r) n) (DeclarationAudit.listPath kind s.path)
        false list items := by
      rw [DeclarationAudit.listPath,normal]; exact entries
    have run := DeclarationAudit.compile_lexical (span := ts) (ρ := ρ) (nested := ρ)
      (semi := semi) shape indexed
    rw [good,same] at run
    rw [leaf,req.noTail]
    exact run
  · rw [item,leaf]
    exact lexical_matches bound

theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .VariableStatement ∨ k = .LexicalDeclaration)
    (ready : Ready r opts n y s k) : Local r opts (config r (base r) n) y s := by
  rcases kind with rfl|rfl
  · exact variable_local ok req ready
  · exact lexical_local ok req ready


theorem Route.contains (p : Route n startPath x path) (tag : x.symbol = some nt) :
    n.contains nt = true := by
  have promote : ∀ node site, Route n startPath node site →
      node.contains nt = true → n.contains nt = true := by
    intro node site route
    induction route with
    | self => exact id
    | child _ _ index ih =>
      intro hit
      apply ih
      rw [Node.contains,Node.fold,Supplemental.fold_children]
      apply Bool.or_eq_true_iff.mpr
      exact .inr (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? index),hit⟩)
  apply promote _ _ p
  cases x <;> rw [Node.contains,Node.fold] <;> simp only [tag,beq_self_eq_true,Bool.true_or]

/-- Lists of uninitialized identifiers need no translation premise.
This includes repeated variable names, escaped identifiers and inserted
semicolons. -/
theorem ready_plain (noExpr : s.tree.contains .AssignmentExpression = false)
    (noPattern : s.tree.contains .BindingPattern = false) : Ready r opts n y s k := by
  intro x path route
  unfold Demand
  split
  · rename_i tag
    exact False.elim (Bool.false_ne_true (noExpr.symm.trans (route.contains tag)))
  · rename_i tag
    exact False.elim (Bool.false_ne_true (noPattern.symm.trans (route.contains tag)))
  · exact True.intro

theorem local_plain (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .VariableStatement ∨ k = .LexicalDeclaration)
    (noExpr : s.tree.contains .AssignmentExpression = false)
    (noPattern : s.tree.contains .BindingPattern = false) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_plain noExpr noPattern)

end Ecma262.Runtime.StatementAudit.Bindings
