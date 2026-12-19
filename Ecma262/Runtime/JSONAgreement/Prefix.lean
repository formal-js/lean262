module

public import Ecma262.Runtime.JSONAgreement.Reduction

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar SourceAgreement.Localization JSONScript

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The next token after a complete JSON value. The final parenthesis
is supplied by the supplemental grammar. -/
def Follows (rest : Stream) := ∃ t tail, rest = t :: tail ∧
  (t.text = [41] ∨ t.text = [44] ∨ t.text = [93] ∨ t.text = [125])

def Stops (nt : NT) (src tail : Stream) : Prop :=
  ∀ ⦃env ts rest kids⦄, Licensed {} nt env ts rest kids → ts ++ rest = src → rest = tail

inductive Kind | atom | negative | array | object
  deriving DecidableEq

namespace Prefix


def keywords : List (List Nat) :=
  [[110,117,108,108],[116,114,117,101],[102,97,108,115,101]]

def atom (word : List Nat) : Bool :=
  keywords.contains word || word.head?.any (fun d => d == 34 || Lexical.digits.contains d)

def begins (k : Kind) (word : List Nat) : Bool :=
  match k with
  | .atom => atom word
  | .negative => word == [45]
  | .array => word == [91]
  | .object => word == [123]

/-- Only a single primary route survives on each kind of value. -/
def leaf (_k : Kind) : NT → Bool
  | .Identifier | .Literal | .ArrayLiteral | .ObjectLiteral => true
  | _ => false

def upper : List NT :=
  [.AssignmentExpression,.ConditionalExpression,.ShortCircuitExpression,
   .CoalesceExpressionHead,.LogicalORExpression,.LogicalANDExpression,.BitwiseORExpression,.BitwiseXORExpression,
   .BitwiseANDExpression,.EqualityExpression,.RelationalExpression,.ShiftExpression,
   .AdditiveExpression,.MultiplicativeExpression,.ExponentiationExpression,.UnaryExpression]

def lower : List NT :=
  [.UpdateExpression,.LeftHandSideExpression,.NewExpression,.MemberExpression,.PrimaryExpression]

def absent : List NT :=
  [.CoalesceExpression,.ArrowFunction,.ArrowParameters,.AsyncArrowFunction,.YieldExpression,
   .CallExpression,.CoverCallExpressionAndAsyncArrowHead,.OptionalExpression,
   .SuperProperty,.SuperCall,.ImportCall,.MetaProperty,.NewTarget,.ImportMeta,
   .CoverAwaitExpressionAndAwaitUsingDeclarationHead,.IdentifierReference,.BindingIdentifier,
   .FunctionExpression,.ClassExpression,.GeneratorExpression,.AsyncFunctionExpression,
   .AsyncGeneratorExpression,.TemplateLiteral,.SubstitutionTemplate,
   .CoverParenthesizedExpressionAndArrowParameterList]

def tracked := upper ++ lower ++ absent

def viable (k : Kind) (nt : NT) : Bool :=
  upper.contains nt || (k != .negative && lower.contains nt) ||
  match nt with
  | .Literal => k == .atom
  | .ArrayLiteral => k == .array
  | .ObjectLiteral => k == .object
  | _ => false

private def noSuffix : List NT :=
  [.AssignmentOperator,.MultiplicativeOperator,.Arguments,.TemplateLiteral,.SubstitutionTemplate,
   .NoSubstitutionTemplate,.TemplateHead,.OptionalChain]

private theorem closed {p : CodePoint} (ok : p = 41 ∨ p = 44 ∨ p = 93 ∨ p = 125) :
    ParseFailure.Closed {} noSuffix p := by rcases ok with rfl|rfl|rfl|rfl <;> rfl

def cannotFollow (tail : List Atom) : Bool :=
  ([41,44,93,125] : Source).all fun p => ParseFailure.excludesFirst noSuffix p tail

theorem ends (next : Derivation {} (productions {}) env tail stop final)
    (endAt : Follows stop) (bad : cannotFollow tail) : False := by
  obtain ⟨t,ts,rfl,mark⟩ := endAt
  rcases mark with h|h|h|h
  · exact ParseFailure.Closed.noStart (closed (.inl rfl)) next (List.all_eq_true.mp bad _ (by decide)) rfl h
  · exact ParseFailure.Closed.noStart (closed (.inr (.inl rfl))) next (List.all_eq_true.mp bad _ (by decide)) rfl h
  · exact ParseFailure.Closed.noStart (closed (.inr (.inr (.inl rfl)))) next (List.all_eq_true.mp bad _ (by decide)) rfl h
  · exact ParseFailure.Closed.noStart (closed (.inr (.inr (.inr rfl))) ) next (List.all_eq_true.mp bad _ (by decide)) rfl h

def foreign : List NT :=
  [.RegularExpressionLiteral,.PrivateIdentifier,.NoSubstitutionTemplate,.TemplateHead]

def hasUnary : List Atom → Bool
  | [.call .UnaryExpression _] => true
  | _ => false

/-- A parameterized FIRST certificate. A false result parameter asks
for impossibility, a true one for the exact stopping position. A binary
or postfix form cannot continue beyond a JSON separator. -/
def accepts (k : Kind) (answer : Bool) : List Atom → Bool
  | .call nt _ :: tail =>
    (leaf k nt || tracked.contains nt) &&
      (!viable k nt || (tail.isEmpty && answer) || cannotFollow tail)
  | .word w :: tail => !begins k w ||
    (answer && k == .negative && hasUnary tail)
  | .token nt _ :: _ => foreign.contains nt
  | _ => false

theorem check (k : Kind) :
    tracked.all (fun n => (productions {} n).all fun r => accepts k (viable k n) r.rhs) := by
  cases k <;> rfl

structure At (k : Kind) (src stop : Stream) : Prop where
  follow : Follows stop
  starts : ∃ t tail, src = t :: tail ∧ begins k (t.text.map Fin.val) ∧ Lexical.Starter t.text
  base : ∀ ⦃env nt ts rest kids⦄, leaf k nt → Licensed {} nt env ts rest kids →
    ts ++ rest = src → viable k nt = true ∧ rest = stop
  negative : k = .negative → ∀ ⦃t tail⦄, src = t :: tail → Stops .UnaryExpression tail stop

variable {k : Kind} {src stop : Stream}

private theorem not_foreign (mem : foreign.contains nt)
    (sub : Derivation {} (productions {}) env [.call nt args] (input ps) [])
    (head : Lexical.Starter ps) : False := by
  obtain ⟨p,tail,rfl,hp⟩ := head
  have possible := Lexical.first_of_derive p hp sub (input tail) rfl
  have all : foreign.all (fun n => Lexical.starts.all fun x => !Lexical.possible n x) := by decide +kernel
  have no := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.contains_iff_mem.mp mem)) _ hp
  change Lexical.possible nt p.val = true at possible
  rw [possible] at no
  contradiction

theorem sound (start : At k src stop)
    (d : Derivation {} (productions {}) env body initial final)
    (fit : accepts k answer body) (here : initial = src) : answer = true ∧ final = stop := by
  induction d generalizing answer with
  | @call nt row env args part mid tail final mem enabled sub check next ih _ =>
    rw [accepts] at fit
    obtain ⟨known,route⟩ := Bool.and_eq_true_iff.mp fit
    have head : viable k nt = true ∧ mid = stop := by
      rcases Bool.or_eq_true_iff.mp known with base|tracked
      · exact start.base base ⟨_,mem,enabled,check,sub,rfl⟩ here
      · exact ih (List.all_eq_true.mp (List.all_eq_true.mp (Prefix.check k) _
          (List.contains_iff_mem.mp tracked)) _ mem) here
    rw [head.1] at route
    rcases Bool.or_eq_true_iff.mp route with done | bad
    · cases tail <;> try contradiction
      cases next
      exact ⟨done,head.2⟩
    · cases head.2
      exact False.elim (ends next start.follow bad)
  | word h next _ =>
    obtain ⟨t,tail,eq,first,_⟩ := start.starts
    rw [←here] at eq
    cases eq
    rw [accepts,←h,first] at fit
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at fit
    obtain ⟨⟨done,neg⟩,one⟩ := fit
    unfold hasUnary at one
    split at one <;> try contradiction
    cases next with
    | call mem enabled sub check empty =>
      cases empty
      exact ⟨done,start.negative neg here.symm ⟨_,mem,enabled,check,sub,rfl⟩ rfl⟩
  | token sub _ _ _ =>
    obtain ⟨t,tail,eq,_,starter⟩ := start.starts
    rw [←here] at eq
    cases eq
    exact (not_foreign fit sub starter).elim
  | _ => contradiction

end Prefix
end Ecma262.Runtime.JSONAgreement
