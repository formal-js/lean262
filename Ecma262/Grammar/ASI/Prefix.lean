module

public import Ecma262.Grammar.Tree

@[expose] public section

namespace Ecma262.Grammar.ASI

/-- A semicolon belonging to a lexical declaration also separates clauses
if that declaration occupies the first position in a for header. Any
other descent (e.g. into an initializer's function body) clears the role. -/
def childRole (outer : SemicolonRole) : NT → SemicolonRole
  | .EmptyStatement => .emptyStatement
  | .ForStatement => .forSeparator
  | .DoWhileStatement => .doWhileEnd
  | .LexicalDeclaration | .UsingDeclaration | .AwaitUsingDeclaration =>
    if outer == .forSeparator then .forSeparator else .other
  | _ => .other

/-- One role per syntactic token of the *actual* derivation. A token's
lexical derivation does not contribute any additional positions. -/
def roles (parent : SemicolonRole) (d : Derivation c g ρ body ts rest) : List SemicolonRole :=
  match d with
  | .done => []
  | .chars (ps := ps) _ next => List.replicate ps.length parent ++ roles parent next
  | .word _ next | .char _ next | .token _ next => parent :: roles parent next
  | .noLT _ next | .look _ next | .skip next | .take next => roles parent next
  | .call (nt := nt) _ _ sub _ next => roles (childRole parent nt) sub ++ roles parent next

theorem roles_count (d : Derivation c g ρ body ts rest) (parent : SemicolonRole) :
    (roles parent d).length + rest.length = ts.length := by
  induction d generalizing parent with
  | done => simp [roles]
  | chars _ _ ih => simp [roles,input,Nat.add_assoc,ih]
  | word _ _ ih | char _ _ ih | token _ _ _ ih =>
    have := ih parent
    simp only [roles,List.length_cons]
    omega
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih parent
  | call _ _ _ _ _ ih next =>
    simp only [roles,List.length_append,Nat.add_assoc,next]
    rw [← List.length_append]
    exact ih _

/-- The only nontrivial span test on a syntactic production in the
generated grammar is IdentifierName but not ReservedWord. The entire
token must meet that exclusion before it can be a prefix of Identifier.
All other syntax-level choices have unconditional span checks. -/
def acceptsPrefix (c : Config) (ρ : Env) (r : Rule) (before : Stream)
    (t : Token) (rest : Stream) : Prop :=
  match r.check with
  | .always => True
  | _ => Derives c ρ r.rhs (before ++ t :: rest) rest ∧
         r.check.holds c (spelling (before ++ [t])) = true

/-- A left-to-right path from the current grammar symbols through exactly
the given prefix and into token t. Earlier lookahead observes seen.
Usually seen is t. At an insertion, seen remains the original token. Earlier siblings need complete
derivations. The production containing t may still be unfinished.
The next two outputs record the immediate syntactic context and whether
we are crossing a no-LineTerminator annotation *at this position*.
The final output distinguishes token nonterminals from fixed words. -/
inductive ReachesWith (c : Config) (t : Token) (rest : Stream) (seen : Token) :
    Env → SemicolonRole → List Atom → Stream → SemicolonRole → Bool → Option NT → Prop
  | word (matchesWord : t.text.map Fin.val = spelling') :
      ReachesWith c t rest seen ρ parent (.word spelling' :: body) [] parent false none
  | token (lex : Derives c ρ [.call nt args] (input t.text) []) :
      ReachesWith c t rest seen ρ parent (.token nt args :: body) [] parent false (some nt)
  | prior (past : Derives c ρ [a] (part ++ (suffix ++ seen :: rest)) (suffix ++ seen :: rest))
      (next : ReachesWith c t rest seen ρ parent body suffix role restricted kind) :
      ReachesWith c t rest seen ρ parent (a :: body) (part ++ suffix) role restricted kind
  | take (sub : ReachesWith c t rest seen ρ parent [a] before role restricted kind) :
      ReachesWith c t rest seen ρ parent (.opt a :: body) before role restricted kind
  | call (rule : r ∈ productions c nt)
      (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c ρ args p = b)
      (check : acceptsPrefix c (bindArgs c ρ args) r before seen rest)
      (sub : ReachesWith c t rest seen (bindArgs c ρ args) (childRole parent nt) r.rhs
        before role restricted kind) :
      ReachesWith c t rest seen ρ parent (.call nt args :: body) before role restricted kind
  | restricted (first : ReachesWith c t rest seen ρ parent [a] [] role false kind) :
      ReachesWith c t rest seen ρ parent (.noLT :: a :: body) [] role true kind

abbrev Reaches (c : Config) (t : Token) (rest : Stream) := ReachesWith c t rest t

namespace Reaches
export ReachesWith (word token prior take call restricted)
end Reaches

abbrev atObserved (c : Config) (goal : NT) (args : List Argument) (before : Stream)
    (t : Token) (rest : Stream) (seen : Token) (role : SemicolonRole) (restricted : Bool)
    (kind : Option NT) : Prop :=
  ReachesWith c t rest seen (fun _ => false) .other [.call goal args] before role restricted kind

/-- The grammar and all parameters are fixed by the enclosing parse goal.
Lookahead uses the real suffix, not a fabricated continuation. -/
def atToken (c : Config) (goal : NT) (args : List Argument) (before : Stream)
    (t : Token) (rest : Stream) (role : SemicolonRole) (restricted : Bool)
    (kind : Option NT) : Prop :=
  Reaches c t rest (fun _ => false) .other [.call goal args] before role restricted kind

def allowed (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (t : Token) (rest : Stream) : Prop :=
  ∃ role gap kind, atToken c goal args before t rest role gap kind

def restrictedToken (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (t : Token) (rest : Stream) : Prop :=
  ∃ role kind, atToken c goal args before t rest role true kind

/-- Permission for a lexical token concerns the context before scanning
that token. In particular a return or throw with a restricted operand can
permit a regexp before the line terminator is acted on by ASI. -/
def permits (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (nt : NT) : Prop :=
  ∃ t role restricted, atToken c goal args before t [] role restricted (some nt)

def lexicalContext (c : Config) (goal : NT) (args : List Argument) (before : Stream)
    (first regexp template : Bool) : Prop :=
  first = true ∨
  ((regexp = true ↔ permits c goal args before .RegularExpressionLiteral) ∧
   (template = true ↔ permits c goal args before .TemplateMiddle ∨
     permits c goal args before .TemplateTail))

theorem lexicalContext.unique (a : lexicalContext c goal args before first r₁ t₁)
    (b : lexicalContext c goal args before first r₂ t₂) :
    chooseGoal first r₁ t₁ = chooseGoal first r₂ t₂ := by
  cases first with
  | true => rfl
  | false =>
    simp only [lexicalContext,Bool.false_eq_true,false_or] at a b
    have er : r₁ = r₂ := Bool.eq_iff_iff.mpr (a.1.trans b.1.symm)
    have et : t₁ = t₂ := Bool.eq_iff_iff.mpr (a.2.trans b.2.symm)
    rw [er,et]

end Ecma262.Grammar.ASI
