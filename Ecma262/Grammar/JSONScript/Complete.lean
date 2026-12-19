module

public import Ecma262.Grammar.JSONScript.Structure
public import Ecma262.Grammar.JSONScript.Early.Core

@[expose] public section

namespace Ecma262.Grammar.JSONScript

open Supplemental

/-- No supplemental production is pending and the ParseJSON expression
checks succeed, in any parameter environment or enclosing continuation. -/
def Complete (b : Build c nt ts) : Prop :=
  ∀ ρ tail, Certificate (.production nt ts ρ (b.derive ρ tail).forest)

namespace Complete

theorem refined {b : Build c nt ts} (h : Complete b) :
    ∀ ρ tail, fullyRefined (.production nt ts ρ (b.derive ρ tail).forest) = true := fun ρ tail => (h ρ tail).refined

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev literalNT := lexicalNT

def supported : Atom → Bool
  | .call nt _ | .token nt _ => literalNT nt
  | .opt a => supported a
  | _ => true

theorem closure (nt : NT) (c : Config) :
    (!literalNT nt || (productions c nt).all fun r => r.rhs.all supported) = true := by
  cases nt <;> first | rfl | (cases c; rename_i annex _ strict _ _ _; cases annex <;> cases strict <;> rfl)

theorem request_free (ok : literalNT nt)
    (ts : Stream) (env : Env) (children : List Node) :
    request (.production nt ts env children) = none := by
  cases nt <;> first | rfl | contradiction

theorem cons (h : Certificate n) (t : Ready ns) : Ready (n::ns) := List.forall_mem_cons.mpr ⟨h,t⟩

theorem supported_cons : (a::as).all supported ↔ supported a ∧ as.all supported := by simp

scoped macro "certify_json_local" : tactic => `(tactic| (
  refine ⟨rfl, (by first | exact trivial | rfl), rfl, (by intro h; cases h), ?_,
    (by first | rfl | simp [checkNode,validExpressionNode,ExpressionErrors.checkPrimary,validDeleteOperand,
      validNumeric,validString,
      Build.negative,Derivation.forest] <;> rfl),
    (by intro h; cases h), (by first | rfl | simp [LocalSource,sourceWrapper,sourceAllowed,
      Contains.instanceOf,Node.text,Node.span,spelling,Build.negative,Build.emptyObject,
      Build.emptyArray,Build.property,Build.call,Build.chain,Derivation.forest,safeChild, *] <;>
      right <;> repeat' first | rfl | constructor)⟩
  intro kind eq child
  cases eq
  rfl))

theorem literal_prod (h : literalNT nt) (ts : Stream) (env : Env) (children : List Node)
    (ok : Ready children) : Certificate (.production nt ts env children) := by
  cases nt <;> first | contradiction | exact Certificate.lift (by certify_json_local) ok rfl

theorem literal_token (h : literalNT nt) (t : Token) (children : List Node)
    (ok : Ready children) : Certificate (.token nt t children) := by
  cases nt <;> first | contradiction | exact Certificate.lift (by certify_json_local) ok rfl

theorem literal_forest (d : Derivation c (productions c) env body start finish)
    (ok : body.all supported) : Ready d.forest := by
  induction d with
  | done => simp [Ready,Derivation.forest]
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    exact cons (.terminal _) (ih (supported_cons.mp ok).2)
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (supported_cons.mp ok).2
  | take _ ih => exact ih (supported_cons.mpr (supported_cons.mp ok))
  | @call nt r _ _ _ _ _ _ rule _ _ _ _ inside next =>
    obtain ⟨a,b⟩ := supported_cons.mp ok
    change literalNT _ = true at a
    have all := closure nt c
    rw [a] at all
    exact cons (literal_prod a _ _ _ (inside (List.all_eq_true.mp all _ rule))) (next b)
  | token _ _ inside next =>
    obtain ⟨a,b⟩ := supported_cons.mp ok
    exact cons (literal_token a _ _ (inside (supported_cons.mpr ⟨a,rfl⟩))) (next b)

variable {c : Config} {ts xs ys : Stream}

theorem single {t : Token} {parse : Parse c child [] (input t.text)}
    {rule : Rule.mk [] [.token child []] .always ∈ productions c nt}
    (kind : literalNT child)
    (parent : nt = .Literal ∨ nt = .LiteralPropertyName) :
    Complete (Build.token t rule parse) := by
  intro ρ tail
  apply Certificate.lift
  · rcases parent with rfl|rfl <;> certify_json_local
  · exact literal_forest _ (supported_cons.mpr ⟨kind,rfl⟩)
  · rcases parent with rfl|rfl <;> rfl

theorem chain {b : Build c child ts}
    {rule : Rule.mk [] [.call child args] .always ∈ productions c nt}
    (skip : ∀ (ts : Stream) (env : Env) (env' : Env) (children : List Node),
      Local (.production nt ts env [.production child ts env' children]) ∧
      prologueCandidates (.production nt ts env [.production child ts env' children]) = [none])
    (h : Complete b) : Complete (Build.chain rule b) := by
  intro ρ tail
  exact Certificate.lift (skip _ _ _ _).1
    (cons (h _ _) (by simp [Ready,Derivation.forest])) (skip _ _ _ _).2

theorem unary {b : Build c .PrimaryExpression ts} (h : Complete b) :
    Complete b.unary := by
  unfold Build.unary
  iterate 5 apply chain (by intros; constructor; certify_json_local; rfl)
  exact h

theorem assignment {b : Build c .UnaryExpression ts} (h : Complete b) :
    Complete b.assignment := by
  unfold Build.assignment
  iterate 14 apply chain (by intros; constructor; certify_json_local; rfl)
  exact h

theorem literal {b : Build c .Literal ts} (h : Complete b) :
    Complete b.literal := unary (chain (by intros; constructor; certify_json_local; rfl) h)

theorem negative {b : Build c .UnaryExpression ts} {minus : Token}
    {sign : minus.text.map Fin.val = [45]} (h : Complete b) :
    Complete (b.negative sign) := by
  intro ρ tail
  exact Certificate.lift (by certify_json_local) (cons (.terminal _) (cons (h _ _) (by simp [Ready,Derivation.forest]))) rfl

theorem asArray {b : Build c .ArrayLiteral ts} (h : Complete b) :
    Complete b.asArray := assignment (unary (chain (by intros; constructor; certify_json_local; rfl) h))

theorem asObject {b : Build c .ObjectLiteral ts} (h : Complete b) :
    Complete b.asObject := assignment (unary (chain (by intros; constructor; certify_json_local; rfl) h))

theorem forest_mpr {ts ts' : Stream}
    {eq : Derivation c g ρ body ts rest = Derivation c g ρ body ts' rest}
    {d : Derivation c g ρ body ts' rest}
    (align : ts = ts') : (eq.mpr d).forest = d.forest := by cases align; rfl

theorem emptyArray {l r : Token} {left : l.text.map Fin.val = [91]}
    {right : r.text.map Fin.val = [93]} :
    Complete (Build.emptyArray (c := c) left right) := by
  intro ρ tail
  exact Certificate.lift (by certify_json_local) (cons (.terminal _) (cons (.terminal _) (by simp [Ready,Derivation.forest]))) rfl

theorem emptyObject {l r : Token} {left : l.text.map Fin.val = [123]}
    {right : r.text.map Fin.val = [125]} :
    Complete (Build.emptyObject (c := c) left right) := by
  intro ρ tail
  exact Certificate.lift (by certify_json_local) (cons (.terminal _) (cons (.terminal _) (by simp [Ready,Derivation.forest]))) rfl

theorem array {l r : Token} {left : l.text.map Fin.val = [91]}
    {right : r.text.map Fin.val = [93]} {items : Build c .ElementList ts}
    (h : Complete items) : Complete (Build.array left right items) := by
  intro ρ tail
  simp only [Build.array]
  rw [forest_mpr (by simp),forest_mpr (by simp),forest_mpr (by simp)]
  exact Certificate.lift (by certify_json_local)
    (cons (.terminal _) (cons (h _ _) (cons (.terminal _) (by simp [Ready,Derivation.forest])))) rfl

theorem object {l r : Token} {left : l.text.map Fin.val = [123]}
    {right : r.text.map Fin.val = [125]} {items : Build c .PropertyDefinitionList ts}
    (h : Complete items) : Complete (Build.object left right items) := by
  intro ρ tail
  simp only [Build.object]
  rw [forest_mpr (by simp),forest_mpr (by simp),forest_mpr (by simp)]
  exact Certificate.lift (by certify_json_local)
    (cons (.terminal _) (cons (h _ _) (cons (.terminal _) (by simp [Ready,Derivation.forest])))) rfl

theorem first {b : Build c .AssignmentExpression ts} (h : Complete b) :
    Complete b.first := by
  intro ρ tail
  exact Certificate.lift (by certify_json_local) (cons (h _ _) (by simp [Ready,Derivation.forest])) rfl

theorem more {t : Token} {mark : t.text.map Fin.val = [44]}
    {items : Build c .ElementList xs} {value : Build c .AssignmentExpression ys}
    (prev : Complete items) (h : Complete value) : Complete (items.more mark value) := by
  intro ρ tail
  simp only [Build.more]
  rw [forest_mpr (by simp)]
  exact Certificate.lift (by certify_json_local)
    (cons (prev _ _) (cons (.terminal _) (cons (h _ _) (by simp [Ready,Derivation.forest])))) rfl

theorem property {key mark : Token} {p : Parse c .StringLiteral [] (input key.text)}
    {colon : mark.text.map Fin.val = [58]} {value : Build c .AssignmentExpression ts}
    (h : Complete value) : Complete (Build.property p colon value) := by
  let literalName : Build c .LiteralPropertyName [key] := Build.token key (.tail _ (.head _)) p
  let propertyName : Build c .PropertyName [key] := Build.chain (.head _) literalName
  have name : Complete propertyName := chain (by intros; constructor; certify_json_local; rfl) (single rfl (.inr rfl))
  intro ρ tail
  exact Certificate.lift (by certify_json_local)
    (cons (name _ _) (cons (.terminal _) (cons (h _ _) (by simp [Ready,Derivation.forest])))) rfl

theorem firstMember {b : Build c .PropertyDefinition ts} (h : Complete b) :
    Complete b.firstMember := chain (by intros; constructor; certify_json_local; rfl) h

theorem nextMember {t : Token} {comma : t.text.map Fin.val = [44]}
    {items : Build c .PropertyDefinitionList xs} {entry : Build c .PropertyDefinition ys}
    (prev : Complete items) (h : Complete entry) : Complete (items.nextMember comma entry) := by
  intro ρ tail
  simp only [Build.nextMember]
  rw [forest_mpr (by simp)]
  exact Certificate.lift (by certify_json_local)
    (cons (prev _ _) (cons (.terminal _) (cons (h _ _) (by simp [Ready,Derivation.forest])))) rfl

theorem direct {t : Token} {parse : Parse c child [] (input t.text)}
    {rule : Rule.mk [] [.token child []] .always ∈ productions c .Literal}
    (kind : literalNT child) :
    Complete (Build.token t rule parse).literal.assignment :=
  assignment (literal (single kind (.inl rfl)))

end Complete
end Ecma262.Grammar.JSONScript
