module

public import Ecma262.Grammar.ModuleSyntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExportAudit
open Grammar

set_option maxRecDepth 8192

/-- Retain the exact lexical node. In particular, quoting a source name
changes the local early error even for identical decoded StringValues. -/
structure Spelling where
  span : Stream
  env : Env
  quoted : Bool
  token : Token
  lexical : List Node

def Spelling.leaf (s : Spelling) : Node :=
  .token (if s.quoted then .StringLiteral else .IdentifierName) s.token s.lexical

def Spelling.node (s : Spelling) : Node :=
  .production .ModuleExportName s.span s.env [s.leaf]

structure Pair where
  source : Spelling
  destination : Spelling

def Pair.nodes (p : Pair) := (p.source.node,p.destination.node)

inductive Specifier : Node → Pair → Prop where
  | single (x : Spelling) :
      Specifier (.production .ExportSpecifier ts ρ [x.node]) ⟨x,x⟩
  | renamed (x y : Spelling) :
      Specifier (.production .ExportSpecifier ts ρ [x.node,.terminal middle,y.node]) ⟨x,y⟩

inductive Sequence : Node → List Pair → Prop where
  | single (first : Specifier n p) : Sequence (.production .ExportsList ts ρ [n]) [p]
  | append (prior : Sequence n ps) (last : Specifier m p) :
      Sequence (.production .ExportsList ts ρ [n,.terminal middle,m]) (ps ++ [p])

inductive Named : Node → List Pair → Prop where
  | empty : Named (.production .NamedExports ts ρ [.terminal a,.terminal b]) []
  | list (seq : Sequence n ps) :
      Named (.production .NamedExports ts ρ [.terminal a,n,.terminal b]) ps
  | trailing (seq : Sequence n ps) :
      Named (.production .NamedExports ts ρ [.terminal a,n,.terminal comma,.terminal b]) ps

inductive Remote where
  | star
  | namespaceObject (name : Spelling)
  | named (xs : List Pair)

inductive From : Node → Remote → Prop where
  | star : From (.production .ExportFromClause ts ρ [.terminal a]) .star
  | namespaceObject (x : Spelling) : From
      (.production .ExportFromClause ts ρ [.terminal a,.terminal b,x.node]) (.namespaceObject x)
  | named (body : Named n pairs) :
      From (.production .ExportFromClause ts ρ [n]) (.named pairs)

variable {c : Config} {ρ : Env} {ts rest : Stream} {r : Rule}

private theorem spelling (rule : r ∈ productions c .ModuleExportName)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (part : Stream) :
    ∃ x : Spelling, .production .ModuleExportName part ρ d.forest = x.node := by
  change _ ∈ rulesModuleExportName at rule
  simp only [rulesModuleExportName,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  all_goals cases d; rename_i next; cases next
  · exact ⟨⟨_,_,false,_,_⟩,rfl⟩
  · exact ⟨⟨_,_,true,_,_⟩,rfl⟩

private theorem specifier (rule : r ∈ productions c .ExportSpecifier)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (part : Stream) :
    ∃ p, Specifier (.production .ExportSpecifier part ρ d.forest) p := by
  change _ ∈ rulesExportSpecifier at rule
  simp only [rulesExportSpecifier,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases d with
    | @call _ _ _ _ span _ _ _ first _ sub _ tail =>
      cases tail
      obtain ⟨x,h⟩ := spelling first sub span
      simp only [Derivation.forest,h]
      exact ⟨_,.single x⟩
  · cases d with
    | @call _ _ _ _ span _ _ _ first _ sub _ tail =>
      cases tail; rename_i next
      cases next with
      | @call _ _ _ _ other _ _ _ last _ sub' _ done =>
        cases done
        obtain ⟨x,h⟩ := spelling first sub span
        obtain ⟨y,k⟩ := spelling last sub' other
        simp only [Derivation.forest,h,k]
        exact ⟨_,.renamed x y⟩

private inductive Part : List Atom → Prop
  | first : Part [.call .ExportSpecifier []]
  | more : Part [.call .ExportsList [],.word [44],.call .ExportSpecifier []]

private theorem partOf {r : Rule} (rule : r ∈ productions c .ExportsList) : Part r.rhs := by
  change _ ∈ rulesExportsList at rule
  simp only [rulesExportsList,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · exact .first
  · exact .more

private theorem sequence {body : List Atom}
    (d : Derivation c (productions c) ρ body ts rest) (rule : Part body) (part : Stream) :
    ∃ ps, Sequence (.production .ExportsList part ρ d.forest) ps := by
  induction d generalizing part <;> cases rule
  case call.first span _ _ _ mem _ sub _ tail removed =>
    cases tail
    obtain ⟨_,h⟩ := specifier mem sub span
    exact ⟨_,.single h⟩
  case call.more span _ _ _ mem _ sub ih tail removed =>
    clear removed
    obtain ⟨_,h⟩ := ih (partOf mem) span
    cases tail; rename_i next
    cases next with
    | @call _ _ _ _ other _ _ _ last _ sub' _ done =>
      cases done
      obtain ⟨_,k⟩ := specifier last sub' other
      exact ⟨_,.append h k⟩

private theorem named (rule : r ∈ productions c .NamedExports)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (part : Stream) :
    ∃ ps, Named (.production .NamedExports part ρ d.forest) ps := by
  change _ ∈ rulesNamedExports at rule
  simp only [rulesNamedExports,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases d; rename_i next; cases next; rename_i done; cases done
    exact ⟨_,.empty⟩
  · cases d; rename_i next
    cases next with
    | @call _ _ _ _ span _ _ _ mem _ sub _ tail =>
      obtain ⟨_,h⟩ := sequence sub (partOf mem) span
      cases tail with
      | skip close =>
        cases close; rename_i done; cases done
        exact ⟨_,.list h⟩
      | take comma =>
        cases comma; rename_i close; cases close; rename_i done; cases done
        exact ⟨_,.trailing h⟩

private theorem fromClause (rule : r ∈ productions c .ExportFromClause)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (part : Stream) :
    ∃ kind, From (.production .ExportFromClause part ρ d.forest) kind := by
  change _ ∈ rulesExportFromClause at rule
  simp only [rulesExportFromClause,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl
  · cases d; rename_i next; cases next
    exact ⟨_,.star⟩
  · cases d; rename_i asWord; cases asWord; rename_i next
    cases next with
    | @call _ _ _ _ span _ _ _ mem _ sub _ tail =>
      cases tail
      obtain ⟨x,h⟩ := spelling mem sub span
      simp only [Derivation.forest,h]
      exact ⟨_,.namespaceObject x⟩
  · cases d with
    | @call _ _ _ _ span _ _ _ mem _ sub _ tail =>
      cases tail
      obtain ⟨_,h⟩ := named mem sub span
      exact ⟨_,.named h⟩


inductive Form where
  | fromModule (clause : Node) (kind : Remote) (src : Node) (attrs : Option Node)
  | localList (body : Node) (xs : List Pair)
  | direct (decl : Node)
  | defaultDeclaration (decl : Node)
  | defaultExpression (expr : Node)

inductive Declaration : Node → Form → Prop where
  | fromModule (clause : From n kind) :
      Declaration (.production .ExportDeclaration us σ [.terminal a,n,.production .FromClause st se sc,.terminal b])
        (.fromModule n kind (.production .FromClause st se sc) none)
  | withAttributes (clause : From n kind) :
      Declaration (.production .ExportDeclaration us σ
        [.terminal a,n,.production .FromClause st se sc,.production .WithClause wt we wc,.terminal b])
        (.fromModule n kind (.production .FromClause st se sc) (some (.production .WithClause wt we wc)))
  | localList (body : Named n xs) :
      Declaration (.production .ExportDeclaration us σ [.terminal a,n,.terminal b]) (.localList n xs)
  | direct (tag : nt = .VariableStatement ∨ nt = .Declaration) :
      Declaration (.production .ExportDeclaration us σ [.terminal a,.production nt span env cs])
        (.direct (.production nt span env cs))
  | defaultDeclaration (tag : nt = .HoistableDeclaration ∨ nt = .ClassDeclaration) :
      Declaration (.production .ExportDeclaration us σ
        [.terminal a,.terminal b,.production nt span env cs])
        (.defaultDeclaration (.production nt span env cs))
  | defaultExpression :
      Declaration (.production .ExportDeclaration us σ
        [.terminal a,.terminal b,.production .AssignmentExpression span env cs,.terminal semi])
        (.defaultExpression (.production .AssignmentExpression span env cs))

/-- Invert the generated grammar, including the optional attribute clause,
the trailing comma, all recursive list branches and both lookahead guards.
A guard produces no child node. The suffix need not be empty. -/
theorem declaration (rule : r ∈ productions c .ExportDeclaration)
    (d : Derivation c (productions c) ρ r.rhs ts rest) (part : Stream) :
    ∃ form, Declaration (.production .ExportDeclaration part ρ d.forest) form := by
  change _ ∈ rulesExportDeclaration at rule
  simp only [rulesExportDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases d; rename_i next
  · cases next with
    | @call _ _ _ _ span _ _ _ mem _ sub _ source =>
      obtain ⟨_,h⟩ := fromClause mem sub span
      cases source; rename_i attrs
      cases attrs with
      | skip semi =>
        cases semi; rename_i done; cases done
        exact ⟨_,.fromModule h⟩
      | take attr =>
        cases attr; rename_i semi; cases semi; rename_i done; cases done
        exact ⟨_,.withAttributes h⟩
  · cases next with
    | @call _ _ _ _ span _ _ _ mem _ sub _ semi =>
      obtain ⟨_,h⟩ := named mem sub span
      cases semi; rename_i done; cases done
      exact ⟨_,.localList h⟩
  · cases next; rename_i done; cases done
    exact ⟨_,.direct (.inl rfl)⟩
  · cases next; rename_i decl; cases decl; rename_i done; cases done
    exact ⟨_,.direct (.inr rfl)⟩
  · cases next; rename_i decl; cases decl; rename_i done; cases done
    exact ⟨_,.defaultDeclaration (.inl rfl)⟩
  · cases next; rename_i decl; cases decl; rename_i done; cases done
    exact ⟨_,.defaultDeclaration (.inr rfl)⟩
  · cases next; rename_i look; cases look; rename_i expr
    cases expr; rename_i semi; cases semi; rename_i done; cases done
    exact ⟨_,.defaultExpression⟩

theorem generated (d : Parse c .ExportDeclaration args ts) :
    ∃ form, Declaration (root d) form := by
  cases d with
  | call rule _ sub _ tail =>
    cases tail
    exact declaration rule sub _

end Ecma262.Runtime.ExportAudit
