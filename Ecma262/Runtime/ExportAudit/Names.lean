module

public import Ecma262.Runtime.ExportAudit.Grammar
public import Ecma262.Runtime.ExportAudit.Partition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar ModuleNames

variable {n : Node} {ps : List Pair}

theorem Specifier.pairs {p : Pair} (form : Specifier n p) :
    namedExportPairs n = .ok [p.nodes] := by cases form <;> rfl

theorem Sequence.pairs (form : Sequence n ps) :
    namedExportPairs n = .ok (ps.map Pair.nodes) := by
  induction form with
  | single first =>
    have h := first.pairs
    cases first <;> exact h
  | @append priorNode xs lastNode p ts ρ middle prior last ih =>
    have eq : namedExportPairs (.production .ExportsList ts ρ [priorNode,.terminal middle,lastNode]) = (do
      let before ← namedExportPairs priorNode
      let one ← namedExportPairs lastNode
      return before ++ one : ModuleResult _) := by cases prior <;> rfl
    rw [eq,ih,last.pairs,List.map_append]
    rfl

theorem Named.pairs (form : Named n ps) :
    namedExportPairs n = .ok (ps.map Pair.nodes) := by
  cases form with
  | empty => rfl
  | list seq | trailing seq =>
    have h := seq.pairs
    cases seq <;> exact h

def Spelling.read (s : Spelling) : ModuleResult JSString := do
  if s.quoted then
    let value ← string s.leaf
    unless UTF16.wellFormed value do throw .syntaxError
    return value
  else identifier s.leaf

theorem Spelling.exportName (s : Spelling) : ModuleNames.exportName s.node = s.read := by
  rcases s with ⟨_,_,q,_,_⟩
  cases q <;> rfl

/-- The string-literal branch includes strict StringLiteral errors and
the string bound, in that order, before IsStringWellFormedUnicode. -/
theorem quoted {ts span : Stream} {ρ env : Env} {t : Token} {x : Node} {xs : List Node} :
    let lit := Node.production .StringLiteral span env (x :: xs)
    let name := Node.production .ModuleExportName ts ρ [.token .StringLiteral t [lit]]
    exportName name =
      if validString true lit then
        match stringSV lit with
        | none => .error .stringLimit
        | some s => if UTF16.wellFormed s then .ok s else .error .syntaxError
      else .error .syntaxError := by
  intro lit name
  change (do
    let s ← string (.token .StringLiteral t [lit])
    unless UTF16.wellFormed s do throw .syntaxError
    return s : ModuleResult _) = _
  have eq : string (.token .StringLiteral t [lit]) = (do
      unless validString true lit do throw .syntaxError
      let some s := stringSV lit | throw .stringLimit
      return s : ModuleResult _) := rfl
  rw [eq]
  cases validString true lit
  · rfl
  · cases stringSV lit with
    | none => rfl
    | some s =>
      simp only [Bind.bind,Except.bind,pure,Except.pure,ite_true]
      cases UTF16.wellFormed s <;> rfl

theorem Spelling.references (s : Spelling) : referencedBindings s.node = .ok [s.leaf] := by
  rcases s with ⟨_,_,q,_,_⟩
  cases q <;> rfl

private def extract (n : Node) : ModuleResult Node := do
  match n with
  | .production .ModuleExportName _ _ [t@(.token .IdentifierName ..)]
  | .production .ModuleExportName _ _ [t@(.token .StringLiteral ..)] => return t
  | _ => invalid n

private theorem extract_all (ps : List Pair) :
    ((ps.map Pair.nodes).map Prod.fst).mapM extract = .ok (ps.map (·.source.leaf)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have eq : extract p.source.node = .ok p.source.leaf := by
      rcases p with ⟨⟨_,_,q,_,_⟩,_⟩
      cases q <;> rfl
    simp only [List.map_cons,List.mapM_cons,ih,show p.nodes.fst = p.source.node from rfl,eq]
    rfl

theorem Named.references (form : Named n ps) :
    referencedBindings n = .ok (ps.map (·.source.leaf)) := by
  have eq : referencedBindings n = (do
    let xs ← List.map Prod.fst <$> namedExportPairs n
    xs.mapM extract : ModuleResult _) := by cases form <;> rfl
  rw [eq,form.pairs]
  exact extract_all ps

def rejectedName (name : JSString) : Bool :=
  let points := (UTF16.stringToCodePoints name).map Fin.val
  ReservedWord.contains points || strictReserved.contains points

def Spelling.check (s : Spelling) : ModuleResult Unit := do
  if s.quoted then throw .syntaxError
  let name ← identifier s.leaf
  if rejectedName name then throw .syntaxError

theorem Spelling.check_eq (s : Spelling) : localReference s.leaf = s.check := by
  rcases s with ⟨_,_,q,_,_⟩
  cases q <;> rfl

def permitted (s : Spelling) : Prop :=
  s.quoted = false ∧ ∃ x, identifier s.leaf = .ok x ∧ rejectedName x = false

theorem Spelling.permitted_iff (s : Spelling) : s.check = .ok () ↔ permitted s := by
  unfold Spelling.check permitted
  cases s.quoted
  · cases identifier s.leaf with
    | error err => simp [Bind.bind,Except.bind]
    | ok name =>
      cases eq : rejectedName name <;> simp [Bind.bind,Except.bind,eq,throw,pure,Except.pure]
  · simp [Bind.bind,Except.bind,throw]

def checkSources : List Pair → ModuleResult Unit
  | [] => .ok ()
  | p :: xs => do p.source.check; checkSources xs

private theorem check_all (ps : List Pair) :
    (do for x in ps.map (·.source.leaf) do localReference x : ModuleResult Unit) =
      checkSources ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.forIn_cons,Spelling.check_eq,checkSources]
    cases p.source.check with
    | error _ => rfl
    | ok u => cases u; exact ih

theorem Named.check (form : Named n ps) :
    checkLocalReferences n = checkSources ps := by
  unfold checkLocalReferences
  rw [form.references]
  exact check_all ps

theorem Named.permitted_iff (form : Named n ps) :
    checkLocalReferences n = .ok () ↔ ∀ p ∈ ps, permitted p.source := by
  rw [form.check]
  clear form
  induction ps with
  | nil => simp [checkSources]
  | cons p ps ih =>
    rw [List.forall_mem_cons,← Spelling.permitted_iff,← ih,checkSources]
    cases p.source.check with
    | error _ => simp [Bind.bind,Except.bind]
    | ok u => cases u; simp [Bind.bind,Except.bind]

end Ecma262.Runtime.ExportAudit
