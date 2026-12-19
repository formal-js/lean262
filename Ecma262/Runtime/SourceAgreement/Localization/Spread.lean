module

public import Ecma262.Runtime.SourceAgreement.Localization.Import

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread
open Grammar LexicalAudit Categories

private def numeric : List NT :=
  [.NumericLiteral,.DecimalLiteral,.DecimalBigIntegerLiteral,.NonDecimalIntegerLiteral,
   .LegacyOctalIntegerLiteral,.NonZeroDigit,.DecimalIntegerLiteral,.DecimalDigit,
   .DecimalDigits,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
   .NonOctalDecimalIntegerLiteral]

private def decimal (p : Nat) := decide (48 ≤ p ∧ p ≤ 57)

private def digit : Atom → Bool
  | .chars ps => ps.any decimal
  | .call nt _ => numeric.contains nt
  | _ => false

private theorem numericRows (c : Config) :
    numeric.all (fun nt => (productions c nt).all (fun r => r.rhs.any digit)) := by rfl

private theorem app (a b : Stream) :
    (spelling (a ++ b)).any decimal = ((spelling a).any decimal || (spelling b).any decimal) := by
  simp only [spelling,List.flatMap_append,List.any_append]

private theorem must (d : Derivation c (productions c) env body ts rest)
    (yes : body.any digit) : (spelling (d.forest.flatMap Node.span)).any decimal := by
  induction d with
  | done => contradiction
  | @chars _ _ _ _ _ ps eq _ ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,app,Notation.spelling_input,eq]
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp yes).imp id ih)
  | call mem _ sub _ _ first second =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,app]
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp yes with active|next
    · have ok := List.all_eq_true.mp (numericRows c) _ (List.contains_iff_mem.mp active)
      have inside := first (List.all_eq_true.mp ok _ mem)
      rw [List.append_cancel_right sub.forest_span] at inside
      exact .inl inside
    · exact .inr (second next)
  | word _ _ ih | char _ _ ih | token _ _ _ ih =>
    rw [Derivation.forest,List.flatMap_cons,app]
    exact Bool.or_eq_true_iff.mpr (.inr (ih yes))
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih yes
  | take _ ih => exact ih (Bool.or_eq_true_iff.mpr (.inr yes))

theorem digitRequired (d : Parse c .NumericLiteral [] (input ps)) :
    (ps.map Fin.val).any decimal = true := by
  have h := must d (by decide)
  have same := d.forest_span
  rw [List.append_nil] at same
  rwa [same,Notation.spelling_input] at h

theorem token (d : Derivation c (productions c) env [.call nt []] ts []) :
    Nonempty (Parse c nt [] ts) := by
  cases d with
  | call m en sub check next =>
    cases next
    exact ⟨.call m en sub check .done⟩

def Special (w : List Nat) := w = [46,46,46] ∨ w = [42]

theorem notSpecial (cat : TokenCategory nt) (d : Parse c nt [] (input ps)) :
    ¬ Special (ps.map Fin.val) := by
  intro special
  have m := member cat d
  by_cases numeric : nt = .NumericLiteral
  · subst nt
    have must := digitRequired d
    rcases special with e|e <;> rw [e] at must <;> contradiction
  simp only [TokenCategory,List.mem_cons,List.not_mem_nil,or_false] at cat
  rcases special with e|e <;> rw [e] at m <;>
    rcases cat with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | exact (by decide) m

def starts : NT → Bool
  | .IdentifierReference | .BindingIdentifier | .Identifier
  | .PrimaryExpression | .CoverParenthesizedExpressionAndArrowParameterList | .Literal
  | .ArrayLiteral | .ObjectLiteral | .PropertyName
  | .LiteralPropertyName | .ComputedPropertyName | .TemplateLiteral
  | .SubstitutionTemplate | .MemberExpression | .SuperProperty
  | .MetaProperty | .NewTarget | .ImportMeta
  | .NewExpression | .CallExpression | .SuperCall
  | .ImportCall | .OptionalExpression | .LeftHandSideExpression
  | .UpdateExpression | .UnaryExpression | .CoverAwaitExpressionAndAwaitUsingDeclarationHead
  | .ExponentiationExpression | .MultiplicativeExpression | .AdditiveExpression
  | .ShiftExpression | .RelationalExpression | .EqualityExpression
  | .BitwiseANDExpression | .BitwiseXORExpression | .BitwiseORExpression
  | .LogicalANDExpression | .LogicalORExpression | .CoalesceExpression
  | .CoalesceExpressionHead | .ShortCircuitExpression | .ConditionalExpression
  | .AssignmentExpression | .AssignmentProperty | .AssignmentElement
  | .DestructuringAssignmentTarget | .Expression | .BindingPattern
  | .ObjectBindingPattern | .ArrayBindingPattern | .BindingProperty
  | .BindingElement | .SingleNameBinding | .FunctionExpression
  | .ArrowFunction | .ArrowParameters | .GeneratorExpression
  | .YieldExpression | .AsyncGeneratorExpression | .ClassExpression
  | .AsyncFunctionExpression | .AsyncArrowFunction | .CoverCallExpressionAndAsyncArrowHead
  | .FormalParameter => true
  | _ => false

private def certified : List Atom → Bool
  | .call nt _ :: _ => starts nt
  | .token nt args :: _ => syntaxAtoms (.token nt args) && args.isEmpty
  | .word w :: _ => w != [46,46,46] && w != [42]
  | .look .. :: more | .noLT :: more => certified more
  | _ => false

private def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
    let nt := NT.ofNat i
    !(starts nt) || (productions c nt).all fun r => certified r.rhs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
private theorem checked (c : Config) : verify c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem rule (h : starts nt = true) (mem : r ∈ productions c nt) :
    certified r.rhs = true := by
  have syn : syntactic nt = true := by
    unfold starts at h
    split at h <;> first | rfl | contradiction
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have cert := List.all_eq_true.mp (checked c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  simp only [eq,h,Bool.not_true,Bool.false_or] at cert
  exact List.all_eq_true.mp cert _ mem

private theorem begin (d : Derivation c (productions c) env body ts rest)
    (ok : certified body = true) (eq : ts = t :: tail) :
    ¬ Special (t.text.map Fin.val) := by
  induction d with
  | word e _ _ =>
    cases eq
    rw [e]
    simp [certified] at ok
    exact fun k => k.elim ok.1 ok.2
  | @token _ nt args _ _ _ _ sub _ _ _ =>
    cases eq
    have no : args = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).2
    subst args
    obtain ⟨p⟩ := token sub
    exact notSpecial (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).1) p
  | call mem _ _ _ _ first _ => exact first (rule ok mem) eq
  | look _ _ ih | noLT _ _ ih => exact ih ok eq
  | _ => contradiction

/-- In particular, an initial ellipsis cannot be swallowed by a numeric
literal beginning with a decimal point, even in a deeply nested choice
of unit productions. -/
theorem excluded (p : Licensed c nt env (t :: tail) rest xs)
    (ok : starts nt = true) : ¬ Special (t.text.map Fin.val) := by
  obtain ⟨_,mem,_,_,d,_⟩ := p
  exact begin d (rule ok mem) rfl

end Ecma262.Runtime.SourceAgreement.Localization.Spread
