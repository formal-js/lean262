module

public import Ecma262.Runtime.SourceBounds.Token

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar Supplemental JSONScript

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def kinds : List NT := [.NullLiteral,.BooleanLiteral,.NumericLiteral,.StringLiteral]

variable {c : Config} {nt : NT} {xs : List Node} {ts rest : Grammar.Stream}
    {ρ : Env} {t : Token} {args : List Argument}

def numberTag (nt : NT) : Bool :=
  NT.NullLiteral.ctorIdx ≤ nt.ctorIdx && nt.ctorIdx ≤ NT.HexDigit.ctorIdx

def tagAtom (tag : NT → Bool) : Atom → Bool
  | .call child _ => tag child
  | .token .. => false
  | .opt a => tagAtom tag a
  | _ => true

def Closed (c : Config) (tag : NT → Bool) : Prop :=
  ∀ k, (!tag k || (productions c k).all fun r => r.rhs.all (tagAtom tag)) = true

theorem numbers (c : Config) : Closed c numberTag := by intro nt; cases nt <;> rfl
theorem lexical_rules (c : Config) : Closed c lexicalNT := by intro nt; cases nt <;> rfl

inductive LexicalTree : Node → Prop where
  | terminal {span : Grammar.Stream} : LexicalTree (.terminal span)
  | production (ok : lexicalNT k) (kids : ∀ n ∈ children, LexicalTree n) :
      LexicalTree (.production k span env children)

def Property (tag : NT → Bool) (n : Node) : Prop :=
  LexicalTree n ∧ ∀ k, tag k = false → n.contains k = false

theorem closed_tree {tag : NT → Bool} (closed : Closed c tag)
    (sub : ∀ k, tag k → lexicalNT k) (p : Derivation c (productions c) ρ body ts rest)
    (ok : body.all (tagAtom tag)) : ∀ n ∈ p.forest, Property tag n := by
  have entry (a : Atom) (tail : List Atom) :
      (a::tail).all (tagAtom tag) ↔ tagAtom tag a ∧ tail.all (tagAtom tag) := by simp
  induction p with
  | done => simp [Derivation.forest]
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨.terminal,fun _ _ => rfl⟩,(ih (((entry ..).mp ok).2))⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (((entry ..).mp ok).2)
  | take _ ih => exact ih ((entry ..).mpr ((entry ..).mp ok))
  | @call child rule _ _ part _ _ _ m _ _ _ _ below next =>
    obtain ⟨a,b⟩ := (entry ..).mp ok
    change tag child = true at a
    have all := closed child
    rw [a] at all
    have inner := below (List.all_eq_true.mp all _ m)
    refine List.forall_mem_cons.mpr ⟨⟨.production (sub _ a) (fun n mem => (inner n mem).1),?_⟩,
      next b⟩
    · intro k excluded
      apply SourceBounds.parent_free
      · intro eq; cases eq; rw [a] at excluded; contradiction
      exact fun n mem => (inner n mem).2 _ excluded
  | token => have bad := ((entry ..).mp ok).1; contradiction

theorem lexical_tree (member : nt ∈ kinds) (p : Parse c nt [] ts) :
    LexicalTree (root p) := by
  have ok : [Atom.call nt []].all (tagAtom lexicalNT) := by
    simp [kinds] at member
    rcases member with rfl|rfl|rfl|rfl <;> rfl
  have f := closed_tree (lexical_rules c) (fun _ k => k) p ok
  rw [Build.parse_forest] at f
  exact (f _ (.head _)).1

theorem complete (member : nt ∈ kinds) (p : Parse c nt [] ts) :
    fullyRefined (root p) = true := by
  have ok : [Atom.call nt []].all Complete.supported := by
    simp [kinds] at member
    rcases member with rfl|rfl|rfl|rfl <;> rfl
  have f := Complete.literal_forest p ok
  rw [Build.parse_forest] at f
  exact (f _ (.head _)).refined

theorem number_free (p : Parse c .NumericLiteral [] ts) (strict : Bool) :
    validString strict (.token .NumericLiteral t [root p]) = true := by
  have sub : ∀ k, numberTag k → lexicalNT k := by
    intro k h
    cases k <;> first | rfl | contradiction
  have f := closed_tree (numbers c) sub p rfl
  rw [Build.parse_forest] at f
  have clear (k : NT) (bad : numberTag k = false) :
      Node.contains k (.token .NumericLiteral t [root p]) = false := by
    apply SourceBounds.parent_free
    · intro eq; cases eq; contradiction
    exact fun n mem => (f n mem).2 _ bad
  simp [validString,clear .LegacyOctalEscapeSequence rfl,clear .NonOctalDecimalEscapeSequence rfl]

inductive Literal (c : Config) : Node → Prop
  | token {nt : NT} {t : Token} (k : nt ∈ kinds) (p : Parse c nt [] (input t.text)) :
      Literal c (.production .Literal span env [.token nt t [root p]])

theorem lexical_node (d : Derivation c (productions c) ρ [.call nt []] ts []) :
    ∃ p : Parse c nt [] ts, d.forest = [root p] := by
  cases d with
  | call rule enabled sub check next =>
    cases next
    refine ⟨.call rule enabled sub check .done,?_⟩
    simp only [Derivation.forest,root,List.append_nil]
    rfl

private theorem ofToken (span : Grammar.Stream) (member : nt ∈ kinds)
    (d : Derivation c (productions c) ρ [.token nt []] ts rest) :
    Literal c (.production .Literal span ρ d.forest) := by
  cases d with
  | token sub next =>
    cases next
    obtain ⟨p,eq⟩ := lexical_node sub
    simp only [Derivation.forest,eq]
    exact .token member p

theorem ofRule (span : Grammar.Stream) (r : Rule) (member : r ∈ productions c .Literal)
    (d : Derivation c (productions c) ρ r.rhs ts rest) :
    Literal c (.production .Literal span ρ d.forest) := by
  change r ∈ rulesLiteral at member
  simp only [rulesLiteral,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  all_goals exact ofToken span (by decide) d

theorem literal_parse (p : Parse c .Literal args ts) : Literal c (root p) := by
  cases p with
  | call rule _ sub _ next =>
    cases next
    exact ofRule _ _ rule sub

/-- Select just the Literal alternative of PrimaryExpression, directly
on a derivation of the generated grammar. -/
def primaryLiteral (n : Node) := n.children.any (·.symbol == some .Literal)

private theorem primary_rule (span : Grammar.Stream) (rule : Rule)
    (member : rule ∈ productions c .PrimaryExpression)
    (sub : Derivation c (productions c) ρ rule.rhs ts rest)
    (form : primaryLiteral (.production .PrimaryExpression span ρ sub.forest)) :
    ∃ n, sub.forest = [n] ∧ Literal c n := by
    change rule ∈ rulesPrimaryExpression at member
    simp only [rulesPrimaryExpression,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases sub <;> rename_i next <;> cases next <;> try contradiction
    rename_i _ inner _ sub
    exact ⟨_,rfl,ofRule _ _ inner sub⟩

theorem primary_parse (p : Parse c .PrimaryExpression args ts)
    (form : primaryLiteral (root p)) :
    ∃ span env n, root p = .production .PrimaryExpression span env [n] ∧ Literal c n := by
  cases p with
  | @call _ rule _ _ _ _ _ _ member _ sub _ next =>
    cases next
    obtain ⟨n,eq,ok⟩ := primary_rule _ rule member sub form
    exact ⟨_,_,n,congrArg (Node.production .PrimaryExpression _ _) eq,ok⟩

end Ecma262.Runtime.LiteralAudit
