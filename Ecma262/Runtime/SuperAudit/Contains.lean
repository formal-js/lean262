module

public import Ecma262.Runtime.SuperAudit.Comparison
public import Ecma262.Runtime.SuperAudit.Restore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SuperAudit
open Grammar Contains

variable {q nt : NT} {n : Node} {xs : List Node} {ts : Stream} {ρ : Env}

/-- Contains sees the leading literal for both forms. The IdentifierName
alternative of SuperProperty returns true by its own special rule. -/
theorem begins_contains (kind : Kind nt) (word : Begins xs) :
    containsSymbol (.production nt ts ρ xs) target = true := by
  obtain ⟨t,tail,rfl,kw⟩ := word
  have hit : instanceOf (.terminal [t]) target = true := by
    change (spelling [t] == keyword) = true
    simp [spelling,kw]
  unfold containsSymbol
  rw [Node.fold,Supplemental.fold_children]
  rcases kind with rfl|rfl
  · change search target .SuperCall _ = true
    simp [search,ordinaryOrGenerator,hit]
  · change search target .SuperProperty _ = true
    simp [search,ordinaryOrGenerator,hit,show (target == GrammarSymbol.terminal "super") = true by rfl]

private theorem direct (kind : Kind q) (ok : Proper n) (hit : instanceOf n (.nt q) = true) :
    containsSymbol n target = true := by
  cases ok with
  | terminal => contradiction
  | token lexical =>
    simp only [instanceOf,Node.symbol,beq_iff_eq,Option.some.injEq] at hit
    subst q
    contradiction
  | production first _ =>
    simp only [instanceOf,Node.symbol,beq_iff_eq,Option.some.injEq] at hit
    subst q
    exact begins_contains kind (first kind)

private structure Related (q : NT) (n : Node) : Prop where
  found : Implies (containsNonterminal n q) (containsSymbol n target)
  computed : Implies (computedPropertyContains n (.nt q)) (computedPropertyContains n target)
  defaultRule : Implies (instanceOf n (.nt q) || containsNonterminal n q)
    (instanceOf n target || containsSymbol n target)

private def results (s : GrammarSymbol) (xs : List Node) : Children :=
  xs.zip (xs.map (Node.fold (foldStep s)))

private theorem left (p : Bool) (h : Implies a b) : Implies (p && a) (p && b) := by
  simp only [Implies,Bool.and_eq_true] at *
  exact And.imp id h

private theorem compare_children (all : ∀ n ∈ xs, Related q n) :
    Comparison q (results (.nt q) xs) (results target xs) := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ => id,fun _ => id,id⟩
  | cons x xs ih =>
    have child := all x (.head _)
    have later := ih fun n mem => all n (.tail _ mem)
    constructor
    · intro nt
      exact congrArg (fun b => (x.symbol == some nt) || b) (later.same nt)
    · intro nt
      exact (left (x.symbol == some nt) child.found).or (later.found nt)
    · intro nt
      exact (left (x.symbol == some nt) child.computed).or (later.computed nt)
    · exact child.defaultRule.or later.defaultRule

private theorem assembled (kind : Kind q) (ok : Proper n)
    (found : Implies (containsNonterminal n q) (containsSymbol n target))
    (computed : Implies (computedPropertyContains n (.nt q)) (computedPropertyContains n target)) :
    Related q n := by
  refine ⟨found,computed,?_⟩
  simp only [Implies,Bool.or_eq_true]
  exact fun h => .inr (h.elim (direct kind ok) found)

private theorem related (kind : Kind q) (ok : Proper n) : Related q n := by
  induction ok with
  | terminal => exact assembled kind .terminal id id
  | token lexical => exact assembled kind (.token lexical) id id
  | production first children ih =>
    have c := compare_children ih
    apply assembled kind (.production first children)
    · unfold containsNonterminal containsSymbol
      rw [Node.fold,Node.fold,Supplemental.fold_children,Supplemental.fold_children]
      exact c.searchRule kind _
    · unfold computedPropertyContains
      rw [Node.fold,Node.fold,Supplemental.fold_children,Supplemental.fold_children]
      exact c.computedRule _

theorem Proper.contains (ok : Proper n) (kind : Kind q)
    (found : containsNonterminal n q = true) : containsSymbol n target = true :=
  (related kind ok).found found

theorem Proper.computed (ok : Proper n) (kind : Kind q)
    (found : computedPropertyContains n (.nt q) = true) :
    computedPropertyContains n target = true :=
  (related kind ok).computed found

theorem noSuper (parsed : ASI.RefinedText c goal args src tree)
    (absent : containsSymbol tree (.terminal "super") = false) :
    containsNonterminal tree .SuperCall = false ∧
      containsNonterminal tree .SuperProperty = false := by
  have ok := Proper.text parsed
  have both (q : NT) (kind : Kind q) : containsNonterminal tree q = false := by
    cases h : containsNonterminal tree q with
    | false => rfl
    | true =>
      have found := ok.contains kind h
      exact absurd found (by rw [target,absent]; decide)
  exact ⟨both _ (.inl rfl),both _ (.inr rfl)⟩

end Ecma262.Runtime.SuperAudit
