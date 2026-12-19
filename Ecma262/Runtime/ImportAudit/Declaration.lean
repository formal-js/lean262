module

public import Ecma262.Runtime.ImportAudit.With

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar ModuleNames
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Raw where
  src : Node
  attrs : List RawAttribute
  specs : List Spec

inductive Declaration : Branch → Raw → Prop where
  | effect (spec : Branch) : Declaration
      ⟨ts,ρ,[.terminal w,spec.node .ModuleSpecifier,.terminal semi]⟩
      ⟨spec.node .ModuleSpecifier,[],[]⟩
  | effectWith (spec : Branch) (attrs : With a ys) : Declaration
      ⟨ts,ρ,[.terminal w,spec.node .ModuleSpecifier,a.node .WithClause,.terminal semi]⟩
      ⟨spec.node .ModuleSpecifier,ys,[]⟩
  | fromClause (src : Branch) (clause : Clause .ImportClause b xs) : Declaration
      ⟨ts,ρ,[.terminal w,b.node .ImportClause,src.node .FromClause,.terminal semi]⟩
      ⟨src.node .FromClause,[],xs⟩
  | fromWith (src : Branch) (clause : Clause .ImportClause b xs) (attrs : With a ys) :
      Declaration ⟨ts,ρ,[.terminal w,b.node .ImportClause,src.node .FromClause,
        a.node .WithClause,.terminal semi]⟩ ⟨src.node .FromClause,ys,xs⟩

theorem generatedDeclaration (rule : r ∈ productions cfg .ImportDeclaration)
    (d : Derivation cfg (productions cfg) ρ r.rhs src rest) (span : Stream) :
    ∃ raw, Declaration ⟨span,ρ,d.forest⟩ raw := by
  change r ∈ rulesImportDeclaration at rule
  simp only [rulesImportDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases d with
    | word _ next =>
      cases next with
      | call ruleC _ sub _ next =>
        obtain ⟨_,choice⟩ := clause ruleC sub _
        cases next with
        | call _ _ _ _ more =>
          cases more with
          | skip last =>
            cases last with
            | word _ done =>
              cases done
              exact ⟨_,.fromClause ⟨_,_,_⟩ choice⟩
          | take more =>
            cases more with
            | call ruleW _ body _ last =>
              obtain ⟨_,attrs⟩ := generatedWith ruleW body _
              cases last with
              | word _ done =>
                cases done
                exact ⟨_,.fromWith ⟨_,_,_⟩ choice attrs⟩
  · cases d with
    | word _ next =>
      cases next with
      | call _ _ _ _ more =>
        cases more with
        | skip last =>
          cases last with
          | word _ done =>
            cases done
            exact ⟨_,.effect ⟨_,_,_⟩⟩
        | take more =>
          cases more with
          | call ruleW _ body _ last =>
            obtain ⟨_,attrs⟩ := generatedWith ruleW body _
            cases last with
            | word _ done =>
              cases done
              exact ⟨_,.effectWith ⟨_,_,_⟩ attrs⟩

def request (src : Node) (attrs : List RawAttribute) : ModuleResult ModuleRequest := do
  let name ← specifier src
  let pairs ← attrs.mapM decode
  if Unique pairs then return ⟨name,sortAttributes pairs⟩
  throw .syntaxError

def check (raw : Raw) : ModuleResult ModuleSyntax := do
  let q ← request raw.src raw.attrs
  let es ← raw.specs.mapM (entry q)
  if (importedLocalNames es).Nodup then return {requests := [q], imports := es}
  throw .syntaxError

private theorem absent (src : Node) : requestFrom src none = request src [] := by
  simp only [requestFrom,request,List.mapM_nil,pure_bind,sortAttributes,List.mergeSort_nil]
  rfl

private theorem present (src : Node) (attrs : With a ys) :
    requestFrom src (some (a.node .WithClause)) = request src ys := by
  have eq : requestFrom src (some (a.node .WithClause)) = (do
      let name ← specifier src
      let pairs ← withClauseToAttributes (a.node .WithClause)
      unless validAttributeKeys pairs do throw .syntaxError
      return ⟨name,pairs⟩) := rfl
  rw [eq,attrs.decoded]
  simp only [request,bind_assoc,pure_bind]
  congr 1; funext name
  congr 1; funext pairs
  simp only [sorted_keys]
  split <;> rfl

private def assemble (req : ModuleResult ModuleRequest) (c : Option Node) :
    ModuleResult ModuleSyntax := do
  let q ← req
  let es ← match c with
    | none => pure []
    | some b => importEntriesForModule b q
  unless validImportBindings es do throw .syntaxError
  return {requests := [q], imports := es}

private theorem without (src : Node) (ys : List RawAttribute) :
    assemble (request src ys) none = check ⟨src,ys,[]⟩ := by
  cases req : request src ys <;> simp only [check,req] <;> rfl

private theorem withClause (src : Node) (ys : List RawAttribute) (shape : Clause .ImportClause b xs) :
    assemble (request src ys) (some (b.node .ImportClause)) = check ⟨src,ys,xs⟩ := by
  simp only [assemble,check,shape.entries,validImportBindings,decide_eq_true_eq]
  congr 1

theorem Declaration.result (form : Declaration b raw) :
    importDeclarationSyntax (b.node .ImportDeclaration) = check raw := by
  cases form with
  | effect spec =>
    change assemble (requestFrom (spec.node .ModuleSpecifier) none) none = _
    rw [absent,without]
  | effectWith spec attrs =>
    change assemble (requestFrom (spec.node .ModuleSpecifier) (some _)) none = _
    rw [present _ attrs,without]
  | fromClause src shape =>
    change assemble (requestFrom (src.node .FromClause) none) (some _) = _
    rw [absent]
    exact withClause _ _ shape
  | fromWith src shape attrs =>
    change assemble (requestFrom (src.node .FromClause) (some _)) (some _) = _
    rw [present _ attrs]
    exact withClause _ _ shape

theorem Declaration.names (form : Declaration b raw)
    (read : raw.specs.mapM (entry q) = .ok es) :
    boundNames (b.node .ImportDeclaration) = .ok (importedLocalNames es) := by
  cases form with
  | effect | effectWith => cases read; rfl
  | fromClause _ shape | fromWith _ shape _ => exact shape.bound read


theorem Declaration.syntax (form : Declaration b raw) :
    moduleSyntax (b.node .ImportDeclaration) = check raw := form.result

theorem Declaration.decode (form : Declaration b raw)
    (spec : specifier raw.src = .ok name)
    (attrs : raw.attrs.mapM ImportAudit.decode = .ok pairs)
    (imports : raw.specs.mapM (entry ⟨name,sortAttributes pairs⟩) = .ok entries) :
    moduleSyntax (b.node .ImportDeclaration) =
      if Unique pairs ∧ (importedLocalNames entries).Nodup then
        .ok {requests := [⟨name,sortAttributes pairs⟩], imports := entries}
      else .error .syntaxError := by
  rw [form.syntax]
  simp only [check,request,spec,attrs,Bind.bind,Except.bind,pure,Except.pure]
  by_cases attr : Unique pairs
  · simp only [attr,ite_true,imports,true_and]
    split <;> rfl
  · simp only [attr,ite_false,false_and]; rfl

theorem Declaration.duplicate_attributes (form : Declaration b raw)
    (spec : specifier raw.src = .ok name)
    (attrs : raw.attrs.mapM ImportAudit.decode = .ok pairs) (bad : ¬Unique pairs) :
    moduleSyntax (b.node .ImportDeclaration) = .error .syntaxError := by
  rw [form.syntax]
  simp only [check,request,spec,attrs,Bind.bind,Except.bind,pure,Except.pure,bad,ite_false]; rfl

theorem Declaration.duplicate_bindings (form : Declaration b raw)
    (req : request raw.src raw.attrs = .ok q)
    (read : raw.specs.mapM (entry q) = .ok entries)
    (bad : ¬(importedLocalNames entries).Nodup) :
    boundNames (b.node .ImportDeclaration) = .ok (importedLocalNames entries) ∧
    moduleSyntax (b.node .ImportDeclaration) = .error .syntaxError := by
  refine ⟨form.names read,?_⟩
  rw [form.syntax]
  simp only [check,req,read,Bind.bind,Except.bind,bad,ite_false]; rfl

theorem parsed (d : Parse cfg .ImportDeclaration [] tokens) :
    ∃ b raw, root d = b.node .ImportDeclaration ∧ Declaration b raw ∧
      moduleSyntax (root d) = check raw := by
  cases d with
  | call rule _ sub _ next =>
    cases next
    obtain ⟨raw,form⟩ := generatedDeclaration rule sub _
    exact ⟨_,_,rfl,form,form.syntax⟩

end Ecma262.Runtime.ImportAudit
