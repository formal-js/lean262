module

public import Ecma262.Runtime.SourceAgreement.Localization.Punctuation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Nesting
open Grammar LexicalAudit

/-- Lower bounds on the ranks of exposed punctuation. The certificate
below checks the table against every production, including optional
components, both settings of Annex B and all lexical configurations. -/
def threshold : NT → Int
  | .Statement | .Declaration | .BreakableStatement
  | .StatementList | .StatementListItem | .LexicalDeclaration
  | .UsingDeclaration | .AwaitUsingDeclaration | .VariableStatement
  | .EmptyStatement | .ExpressionStatement | .IfStatement
  | .IterationStatement | .DoWhileStatement | .WhileStatement
  | .ForStatement | .ForInOfStatement | .ContinueStatement
  | .BreakStatement | .ReturnStatement | .WithStatement
  | .CaseClauses | .CaseClause | .DefaultClause
  | .LabelledStatement | .LabelledItem | .ThrowStatement
  | .DebuggerStatement | .FunctionBody | .FunctionStatementList
  | .GeneratorBody | .AsyncGeneratorBody | .ClassBody
  | .ClassElementList | .ClassElement | .ClassStaticBlockBody
  | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
  | .ScriptBody | .Module | .ModuleBody
  | .ModuleItemList | .ModuleItem | .ImportDeclaration
  | .ExportDeclaration => 0
  | .ElementList | .Elision | .PropertyDefinitionList
  | .TemplateSpans | .TemplateMiddleList | .ArgumentList
  | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement
  | .Expression | .BindingList | .VariableDeclarationList
  | .BindingPropertyList | .BindingElementList | .BindingElisionElement
  | .UniqueFormalParameters | .FormalParameters | .FormalParameterList
  | .ImportClause | .ImportsList | .WithEntries
  | .ExportsList => 1
  | .SpreadElement | .PropertyDefinition | .CoverInitializedName
  | .Initializer | .ConditionalExpression | .AssignmentExpression
  | .AssignmentProperty | .AssignmentElement | .LexicalBinding
  | .VariableDeclaration | .BindingProperty | .BindingElement
  | .SingleNameBinding | .FormalParameter | .ArrowFunction
  | .ConciseBody | .ExpressionBody | .PropertySetParameterList
  | .YieldExpression | .FieldDefinition | .AsyncArrowFunction
  | .AsyncConciseBody => 2
  | .CoalesceExpression | .CoalesceExpressionHead | .ShortCircuitExpression => 5
  | .LogicalORExpression => 6
  | .LogicalANDExpression => 7
  | .BitwiseORExpression => 8
  | .BitwiseXORExpression => 9
  | .BitwiseANDExpression => 10
  | .EqualityExpression => 11
  | .ShiftExpression | .RelationalExpression => 12
  | .ExponentiationExpression | .MultiplicativeExpression | .AdditiveExpression => 13
  | _ => 14

def delta (nt : NT) : Int := if nt == .TemplateSpans then -1 else 0

def symbol : Atom → Int × Int
  | .call nt _ => (delta nt,threshold nt)
  | .word w => physical w
  | .token nt _ => lexical nt
  | .opt a => symbol a
  | _ => (0,14)

def neutral : Atom → Bool
  | .opt a => (symbol a).1 == 0 && neutral a
  | _ => true

def check (low final : Int) : List Atom → Bool
  | [] => final == 0
  | a :: xs => decide (low ≤ (symbol a).2) &&
    check (low - (symbol a).1 * 15) (final - (symbol a).1) xs

def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
    let nt := NT.ofNat i
    (productions c nt).all fun r => r.rhs.all neutral && check (threshold nt) (delta nt) r.rhs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
theorem checked (c : Config) : verify c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    r.rhs.all neutral = true ∧ check (threshold nt) (delta nt) r.rhs := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have cert := List.all_eq_true.mp (checked c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at cert
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ member)

def stamp (t : Token) := physical (t.text.map Fin.val)
def depth (ts : Stream) : Int := (ts.map (fun t => (stamp t).1)).sum

theorem add (a b : Stream) : depth (a ++ b) = depth a + depth b := by
  simp [depth]

theorem cons (t : Token) (ts : Stream) : depth (t :: ts) = (stamp t).1 + depth ts := by
  simp [depth]

/-- Every token in the span, scored at its depth before consumption,
meets the bound. The net change in depth is fixed by the nonterminal. -/
structure Summary (low final : Int) (ts : Stream) : Prop where
  balance : depth ts = final
  lower : ∀ left t right, ts = left ++ t :: right →
    low ≤ depth left * 15 + (stamp t).2

theorem Summary.empty (low : Int) : Summary low 0 [] := by
  refine ⟨rfl,?_⟩
  rintro (_|⟨_,_⟩) _ _ eq <;> contradiction

theorem Summary.one (t : Token) : Summary (stamp t).2 (stamp t).1 [t] := by
  refine ⟨by simp [depth],?_⟩
  rintro (_|⟨_,tail⟩) u _ eq
  · cases eq; simp [depth]
  · have no := congrArg List.length eq
    simp at no

theorem Summary.append (x : Summary l d ts)
    (y : Summary (low - d*15) (final-d) us) (ok : low ≤ l) :
    Summary low final (ts ++ us) := by
  constructor
  · rw [add,x.balance,y.balance];omega
  intro left t right eq
  rcases List.append_eq_append_iff.mp eq with ⟨more,rfl,h⟩|⟨more,rfl,h⟩
  · have inside := y.lower more t right h
    rw [add,x.balance];omega
  · cases more with
    | nil =>
      rw [List.append_nil] at x
      have inside := y.lower [] t right h.symm
      simp only [x.balance,show depth [] = 0 from rfl] at *
      omega
    | cons u suffix =>
      cases h
      exact Int.le_trans ok (x.lower _ _ _ rfl)


private theorem based (d : Derivation c (productions c) env body ts rest)
    (syn : body.all syntaxAtoms = true) (safe : body.all neutral = true)
    (ok : check low final body = true) :
    Summary low final (d.forest.flatMap Node.span) := by
  induction d generalizing low final with
  | done =>
    have eq := beq_iff_eq.mp ok
    rw [eq]
    exact .empty _
  | char | chars => simp [syntaxAtoms] at syn
  | @word _ _ _ _ _ t eq _ ih =>
    rw [check,symbol,←eq] at ok
    obtain ⟨le,next⟩ := Bool.and_eq_true_iff.mp ok
    exact (Summary.one t).append
      (ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 next)
      (of_decide_eq_true le)
  | @token _ _ _ _ _ _ t sub _ _ ih =>
    rw [check,symbol,←lexical_sound (Bool.and_eq_true_iff.mp syn).1 sub] at ok
    obtain ⟨le,next⟩ := Bool.and_eq_true_iff.mp ok
    exact (Summary.one t).append
      (ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 next)
      (of_decide_eq_true le)
  | look _ _ ih | noLT _ _ ih =>
    simp [check,symbol] at ok
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 ok.2
  | @skip _ _ _ _ a _ ih =>
    have head : neutral (.opt a) = true := (Bool.and_eq_true_iff.mp safe).1
    have zero : (symbol a).1 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp head).1
    simp [check,symbol,zero] at ok
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 ok.2
  | @take _ a body _ _ _ ih =>
    have head : neutral (.opt a) = true := (Bool.and_eq_true_iff.mp safe).1
    exact ih syn (Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp head).2,(Bool.and_eq_true_iff.mp safe).2⟩) ok
  | call mem _ sub _ _ first second =>
    have head := (Bool.and_eq_true_iff.mp syn).1
    obtain ⟨ne,yes⟩ := rule head mem
    have under := first (Bool.and_eq_true_iff.mp (syntax_rule head mem)).1 ne yes
    rw [List.append_cancel_right sub.forest_span] at under
    obtain ⟨le,next⟩ := Bool.and_eq_true_iff.mp ok
    exact under.append
      (second (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 next)
      (of_decide_eq_true le)

theorem summary (h : Licensed c nt env ts rest xs) (syn : syntactic nt = true) :
    Summary (threshold nt) (delta nt) ts := by
  obtain ⟨_,m,_,_,d,rfl⟩ := h
  obtain ⟨safe,yes⟩ := rule syn m
  have result := based d (Bool.and_eq_true_iff.mp (syntax_rule syn m)).1 safe yes
  rwa [List.append_cancel_right d.forest_span] at result

end Ecma262.Runtime.SourceAgreement.Localization.Nesting
