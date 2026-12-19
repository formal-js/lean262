module

public import Ecma262.Grammar.LexicalAudit
public import Ecma262.Grammar.ASI.Control
public import Ecma262.Grammar.ParseFailure.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Operands
open LexicalAudit

/- Proposed certificates for the empty, final and initial tokens of
the syntactic nonterminals. The closure proof below checks every rule,
including every available Annex B alternative, in both modes. -/
private def nullable : NT → Bool
  | .UniqueFormalParameters | .FormalParameters | .FunctionBody | .FunctionStatementList
  | .GeneratorBody | .AsyncGeneratorBody | .ClassStaticBlockBody
  | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script | .Module => true
  | _ => false

private def ending : NT → Bool
  | .CoverParenthesizedExpressionAndArrowParameterList | .ParenthesizedExpression | .ArrayLiteral
  | .ComputedPropertyName | .ImportCall | .Arguments
  | .ArrayAssignmentPattern | .ArrayBindingPattern | .ArrowFormalParameters
  | .SuperCall | .CallMemberExpression | .AssignmentPattern
  | .BindingPattern | .CoverCallExpressionAndAsyncArrowHead | .AsyncArrowHead => true
  | .IdentifierReference | .BindingIdentifier | .LabelIdentifier | .Identifier
  | .PrimaryExpression | .Literal | .ElementList | .SpreadElement | .PropertyDefinitionList
  | .PropertyDefinition | .PropertyName | .LiteralPropertyName | .CoverInitializedName
  | .Initializer | .TemplateLiteral | .SubstitutionTemplate | .TemplateSpans
  | .TemplateMiddleList | .MemberExpression | .SuperProperty | .NewExpression | .CallExpression
  | .ArgumentList | .OptionalExpression | .OptionalChain | .LeftHandSideExpression
  | .UpdateExpression | .UnaryExpression | .CoverAwaitExpressionAndAwaitUsingDeclarationHead
  | .ExponentiationExpression | .MultiplicativeExpression | .AdditiveExpression
  | .ShiftExpression | .RelationalExpression | .EqualityExpression | .BitwiseANDExpression
  | .BitwiseXORExpression | .BitwiseORExpression | .LogicalANDExpression | .LogicalORExpression
  | .CoalesceExpression | .CoalesceExpressionHead | .ShortCircuitExpression
  | .ConditionalExpression | .AssignmentExpression | .AssignmentRestProperty
  | .AssignmentPropertyList | .AssignmentElementList | .AssignmentElisionElement
  | .AssignmentProperty | .AssignmentElement | .AssignmentRestElement
  | .DestructuringAssignmentTarget | .Expression | .BindingList | .LexicalBinding
  | .VariableDeclarationList | .VariableDeclaration | .BindingRestProperty
  | .BindingPropertyList | .BindingElementList | .BindingElisionElement | .BindingProperty
  | .BindingElement | .SingleNameBinding | .BindingRestElement | .ForDeclaration | .ForBinding
  | .CatchParameter | .UniqueFormalParameters | .FormalParameters | .FormalParameterList
  | .FunctionRestParameter | .FormalParameter | .ArrowFunction | .ArrowParameters
  | .ConciseBody | .ExpressionBody | .PropertySetParameterList | .YieldExpression
  | .ClassHeritage | .FieldDefinition | .ClassElementName | .AwaitExpression
  | .AsyncArrowFunction | .AsyncConciseBody | .AsyncArrowBindingIdentifier | .ModuleExportName
  | .ImportClause | .ImportedDefaultBinding | .NameSpaceImport | .FromClause | .ImportsList
  | .ImportSpecifier | .ModuleSpecifier | .ImportedBinding | .WithEntries | .AttributeKey
  | .ExportFromClause | .ExportsList | .ExportSpecifier => true
  | _ => false

private def fresh : NT → Bool
  | .PrimaryExpression | .Literal | .ElementList | .PropertyDefinitionList
  | .PropertyDefinition | .PropertyName | .LiteralPropertyName | .MemberExpression
  | .NewExpression | .CallExpression | .ArgumentList | .OptionalExpression
  | .LeftHandSideExpression | .CallMemberExpression | .UpdateExpression | .UnaryExpression
  | .ExponentiationExpression | .MultiplicativeExpression | .AdditiveExpression
  | .ShiftExpression | .RelationalExpression | .EqualityExpression | .BitwiseANDExpression
  | .BitwiseXORExpression | .BitwiseORExpression | .LogicalANDExpression | .LogicalORExpression
  | .CoalesceExpression | .CoalesceExpressionHead | .ShortCircuitExpression
  | .ConditionalExpression | .AssignmentExpression | .AssignmentPropertyList
  | .AssignmentElementList | .AssignmentElisionElement | .AssignmentProperty
  | .AssignmentElement | .DestructuringAssignmentTarget | .Expression | .Statement
  | .StatementList | .StatementListItem | .BindingPropertyList | .BindingProperty
  | .ExpressionStatement | .LabelledItem | .FunctionBody | .FunctionStatementList
  | .ConciseBody | .ExpressionBody | .MethodDefinition | .GeneratorBody | .AsyncGeneratorBody
  | .ClassBody | .ClassElementList | .ClassElement | .FieldDefinition | .ClassElementName
  | .ClassStaticBlockBody | .ClassStaticBlockStatementList | .AsyncFunctionBody
  | .AsyncArrowFunction | .AsyncConciseBody | .CoverCallExpressionAndAsyncArrowHead | .Script
  | .ScriptBody | .Module | .ModuleBody | .ModuleItemList | .ModuleItem => true
  | _ => false

private def continuation : NT → Bool
  | .PrimaryExpression | .CoverParenthesizedExpressionAndArrowParameterList
  | .ParenthesizedExpression | .Literal | .ArrayLiteral | .ElementList
  | .PropertyDefinitionList | .PropertyDefinition | .PropertyName | .LiteralPropertyName
  | .ComputedPropertyName | .TemplateLiteral | .SubstitutionTemplate | .TemplateSpans
  | .TemplateMiddleList | .MemberExpression | .NewExpression | .CallExpression | .Arguments
  | .ArgumentList | .OptionalExpression | .LeftHandSideExpression | .CallMemberExpression
  | .UpdateExpression | .UnaryExpression | .ExponentiationExpression
  | .MultiplicativeExpression | .MultiplicativeOperator | .AdditiveExpression
  | .ShiftExpression | .RelationalExpression | .EqualityExpression | .BitwiseANDExpression
  | .BitwiseXORExpression | .BitwiseORExpression | .LogicalANDExpression | .LogicalORExpression
  | .CoalesceExpression | .CoalesceExpressionHead | .ShortCircuitExpression
  | .ConditionalExpression | .AssignmentExpression | .AssignmentOperator | .AssignmentPattern
  | .ArrayAssignmentPattern | .AssignmentPropertyList | .AssignmentElementList
  | .AssignmentElisionElement | .AssignmentProperty | .AssignmentElement
  | .DestructuringAssignmentTarget | .Expression | .Statement | .StatementList
  | .StatementListItem | .BindingList | .LexicalBinding | .VariableDeclarationList
  | .VariableDeclaration | .BindingPattern | .ArrayBindingPattern | .BindingPropertyList
  | .BindingElementList | .BindingElisionElement | .BindingProperty | .BindingElement
  | .ExpressionStatement | .ForBinding | .LabelledItem | .CatchParameter
  | .UniqueFormalParameters | .FormalParameters | .FormalParameterList | .FormalParameter
  | .FunctionBody | .FunctionStatementList | .ArrowFunction | .ArrowParameters | .ConciseBody
  | .ExpressionBody | .ArrowFormalParameters | .MethodDefinition | .PropertySetParameterList
  | .GeneratorBody | .AsyncGeneratorBody | .ClassBody | .ClassElementList | .ClassElement
  | .FieldDefinition | .ClassElementName | .ClassStaticBlockBody
  | .ClassStaticBlockStatementList | .AsyncFunctionBody | .AsyncArrowFunction
  | .AsyncConciseBody | .CoverCallExpressionAndAsyncArrowHead | .Script | .ScriptBody | .Module
  | .ModuleBody | .ModuleItemList | .ModuleItem | .ModuleExportName | .ImportsList
  | .ImportSpecifier | .ModuleSpecifier | .WithEntries | .AttributeKey | .ExportsList
  | .ExportSpecifier => true
  | _ => false

-- Spellings that can be fixed words independently of IdentifierName.
-- The rule certificate checks that this exclusion suffices in both profiles.
private def contextual : List (List Nat) :=
  ["as","async","code","from","get","let","meta","native","of","set","static","target","using"].map
    (fun s => s.toList.map Char.toNat)

private def operandText : List Nat → Bool
  | p :: ps => decide (48 ≤ p ∧ p ≤ 57 ∨ 65 ≤ p ∧ p ≤ 90 ∨ 97 ≤ p ∧ p ≤ 122 ∨ p = 36 ∨
        p = 95 ∨ 128 ≤ p) && !ReservedWord.contains (p :: ps) && !contextual.contains (p :: ps)
  | [] => false

private def closes (text : List Nat) := (text == [93]) || (text == [41])

private def candidate (text : List Nat) := operandText text || closes text

def wanted (restricted : Bool) (text : List Nat) : Option NT → Bool
  | none => restricted && ([[47],[47,61],[40],[91],[43],[45]].contains text || text.head? == some 96)
  | some nt => if restricted then nt != .IdentifierName
    else nt == .RegularExpressionLiteral || nt == .NumericLiteral

private structure Edges where
  empty : Bool
  last : Bool
  first : Bool
  gap : Bool := false

private def lexicalEnd (nt : NT) : Bool := nt != .TemplateHead && nt != .TemplateMiddle

private def atom (mode : Bool) : Atom → Edges
  | .call nt _ => ⟨nullable nt,ending nt,if mode then continuation nt else fresh nt,false⟩
  | .token nt _ => ⟨false,lexicalEnd nt,wanted mode [] (some nt),false⟩
  | .word text => ⟨false,candidate text,wanted mode text none,false⟩
  | .noLT | .look .. => ⟨true,false,false,false⟩
  | .opt x => {atom mode x with empty := true}
  | .char _ | .chars _ => ⟨false,false,false,false⟩

private def noLT : Atom → Bool | .noLT => true | _ => false

-- A BindingList here has ~Pattern, even when a general BindingList may start with [.
private def binding : List Atom → Bool
  | .call .BindingList [.pass .In,.pass .Yield,.on .Await,.off .Pattern] :: _ => true
  | _ => false

def edges (mode : Bool) : List Atom → Edges
  | [] => ⟨true,false,false,false⟩
  | a :: body =>
    let left := atom mode a
    let right := edges mode body
    ⟨left.empty && right.empty,
      right.last || (right.empty && left.last),
      left.first || (left.empty && right.first),
      left.gap || (left.empty && right.gap) || (noLT a && !binding body && right.first)⟩

private def fits (small large : Edges) :=
  (!small.empty || large.empty) && (!small.last || large.last) &&
  (!small.first || large.first) && (!small.gap || large.gap)

/-- Every crossing from a possible expression end to the target is
excluded, with one possible exception for a direct closing parenthesis.
Such exceptions must have the control-header form checked below. -/
def disjoint (mode includeParen : Bool) : List Atom → Bool
  | [] => true
  | a :: body =>
    let next := edges mode body
    ((!(atom mode a).last || !(if mode then next.gap else next.first)) ||
      (!includeParen && Control.paren a)) && disjoint mode includeParen body

private def checkRule (nt : NT) (mode : Bool) (r : Rule) :=
  fits (edges mode r.rhs) (atom mode (.call nt [])) &&
    (disjoint mode false r.rhs && (disjoint mode true r.rhs || Control.guarded r.rhs))

private def certificate (g : NT → List Rule) (mode : Bool) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      let nt := NT.ofNat i
      (g nt).all (checkRule nt mode)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem checked (c : Config) (mode : Bool) : certificate (productions c) mode = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> cases mode <;> rfl


private theorem valid (syn : syntactic nt = true) (member : r ∈ productions c nt) (mode : Bool) :
    fits (edges mode r.rhs) (atom mode (.call nt [])) = true ∧
      (disjoint mode false r.rhs && (disjoint mode true r.rhs || Control.guarded r.rhs)) = true := by
  have all := checked c mode
  unfold certificate at all
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checks := List.all_eq_true.mp all _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at checks
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks r member)

open ParseFailure

/-- A spelling test sufficient for the identifiers and numbers in the examples. -/
def Operand (p : Token) : Prop := operandText (p.text.map Fin.val) = true

private def Previous (p : Token) : Prop := candidate (p.text.map Fin.val) = true

private def Clean (p : Token) (before : Stream) : Prop :=
  p.text.map Fin.val = [41] → Control.possible before = false

theorem original (h : Operand p) : Previous p ∧ Clean p before := by
  unfold Operand at h
  exact ⟨Bool.or_eq_true_iff.mpr (.inl h),fun eq => by rw [eq] at h; contradiction⟩

private theorem lexical_end (ok : Previous p)
    (d : Derivation c (productions c) env [.call nt args] (input p.text) []) :
    lexicalEnd nt = true := by
  unfold Previous candidate closes at ok
  cases h : p.text with
  | nil => rw [h] at ok; contradiction
  | cons x xs =>
    rw [h] at ok
    have bounds : 48 ≤ x.val ∧ x.val ≤ 57 ∨ 65 ≤ x.val ∧ x.val ≤ 90 ∨
        97 ≤ x.val ∧ x.val ≤ 122 ∨ x.val = 36 ∨ x.val = 95 ∨ 128 ≤ x.val ∨ x.val = 41 ∨ x.val = 93 := by
      rcases Bool.or_eq_true_iff.mp ok with base|cls
      · have y := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp base).1).1
        omega
      · simp only [List.map_cons,Bool.or_eq_true,beq_iff_eq,List.cons.injEq] at cls
        omega
    have closed : Closed c [.TemplateMiddle,.TemplateHead] x := by
      change (((125 != x.val) && true) && (((96 != x.val) && true) && true)) = true
      simp
      omega
    simp only [lexicalEnd,Bool.and_eq_true,bne_iff_ne]
    constructor <;> intro bad <;> subst nt <;>
      exact Closed.noStart closed d rfl (t := ⟨[x],false,[]⟩) (tail := input xs) (by rw [h];rfl) rfl

/-- After entering a rule we consume its siblings one by one. If the
grammar admits an exceptional control header, retain the reason that
this specific token prefix cannot end there. -/
private def Safe (c : Config) (env : Env) (rest : Stream) (mode : Bool)
    (p : Token) (body : List Atom) (before : Stream) :=
  disjoint mode true body = true ∨
    (disjoint mode false body = true ∧
      (p.text.map Fin.val = [41] → ¬ Control.EndsHere c env rest body before))

private def Ends (p : Token) (e : Edges) (part : Stream) : Prop :=
  (part = [] → e.empty = true) ∧ (part.getLast? = some p → e.last = true)

private theorem Ends.join (left : Ends p (atom mode a) part) (right : Ends p (edges mode body) tail) :
    Ends p (edges mode (a :: body)) (part ++ tail) := by
  constructor
  · intro empty
    obtain ⟨x,y⟩ := List.append_eq_nil_iff.mp empty
    simp [edges,left.1 x,right.1 y]
  · cases tail with
    | nil =>
      intro h
      simp [edges,right.1 rfl,left.2 (by simpa using h)]
    | cons t ts =>
      intro h
      have eq : (t :: ts).getLast? = some p := by simpa [List.getLast?_append] using h
      simp [edges,right.2 eq]

private theorem Ends.extend (h : Ends p a part) (fit : fits a b = true) :
    Ends p b part := by
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at fit
  constructor
  · intro empty
    exact fit.1.1.1.resolve_left (by simp [h.1 empty])
  · intro prev
    exact fit.1.1.2.resolve_left (by simp [h.2 prev])

private theorem ends (d : Derivation c (productions c) env body ts rest)
    (ok : body.all syntaxAtoms = true) (prev : Previous p)
    (eq : ts = part ++ rest) (mode : Bool) : Ends p (edges mode body) part := by
  induction d generalizing part with
  | done =>
    have emp : part = [] := Ecma262.Grammar.LexicalAudit.suffixPart eq rfl
    subst part
    simp [Ends,edges]
  | @word _ _ _ _ _ x text next ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have peq : part = x :: sub := Ecma262.Grammar.LexicalAudit.suffixPart eq (congrArg (x :: ·) tail)
    subst part
    refine Ends.join (part := [x]) ?_ (ih (Bool.and_eq_true_iff.mp ok).2 tail)
    refine ⟨by simp,?_⟩
    simp only [List.getLast?_singleton,Option.some.injEq]
    rintro rfl
    rw [←text]
    exact prev
  | @token _ _ _ _ _ _ x lex next _ ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have peq : part = x :: sub := Ecma262.Grammar.LexicalAudit.suffixPart eq (congrArg (x :: ·) tail)
    subst part
    refine Ends.join (part := [x]) ?_ (ih (Bool.and_eq_true_iff.mp ok).2 tail)
    refine ⟨by simp,?_⟩
    simp only [List.getLast?_singleton,Option.some.injEq]
    rintro rfl
    exact lexical_end prev lex
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact Ends.join (part := []) ⟨fun _ => rfl,by simp⟩ (ih (Bool.and_eq_true_iff.mp ok).2 eq)
  | take _ ih =>
    obtain ⟨emp,last⟩ := ih ok eq
    simp only [edges,atom,Bool.true_and] at emp last ⊢
    constructor
    · intro h
      exact (Bool.and_eq_true_iff.mp (emp h)).2
    · exact last
  | @call nt r env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨front,tailEq⟩ := next.suffix
    have peq : part = chunk ++ front := Ecma262.Grammar.LexicalAudit.suffixPart eq (by rw [tailEq,List.append_assoc])
    subst part
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp ok
    have start := inner (Bool.and_eq_true_iff.mp (syntax_rule syn member)).1 (part := chunk) rfl
    exact Ends.join (start.extend (valid syn member mode).1) (later more tailEq)
  | chars | char => contradiction


private def Reached (mode gap : Bool) (p : Token) (before : Stream) (e : Edges) : Prop :=
  (before = [] → e.first = true ∧ (gap = true → e.gap = true)) ∧
  (before.getLast? = some p → (mode = true → gap = true) → False)

private theorem Reached.mono (h : Reached mode gap p before e)
    (first : e.first = true → large.first = true)
    (boundary : e.gap = true → large.gap = true) :
    Reached mode gap p before large :=
  ⟨fun empty => ⟨first (h.1 empty).1,fun g => boundary ((h.1 empty).2 g)⟩,h.2⟩

private theorem Reached.extend (h : Reached mode gap p before e)
    (fit : fits e large = true) : Reached mode gap p before large := by
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at fit
  exact h.mono (fun ok => fit.1.2.resolve_left (by simp [ok]))
    (fun ok => fit.2.resolve_left (by simp [ok]))

private def idFirst (c : Config) (env : Env) : List Atom → Prop
  | .call .BindingList args :: _ | .call .LexicalBinding args :: _ =>
    bindArgs c env args .Pattern = false
  | .call .BindingIdentifier _ :: _ | .call .Identifier _ :: _ |
    .token .IdentifierName _ :: _ | .word [121,105,101,108,100] :: _ |
    .word [97,119,97,105,116] :: _ => True
  | _ => False

private theorem id_nonempty (ok : idFirst c env (a :: body)) :
    syntaxAtoms a = true ∧ (atom mode a).empty = false := by
  unfold idFirst at ok
  split at ok <;> first | contradiction | (rename_i eqh; cases eqh)
  all_goals exact ⟨rfl,rfl⟩

private theorem id_call (ok : idFirst c env (.call nt args :: body))
    (mem : r ∈ productions c nt)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c env args p = b) :
    idFirst c (bindArgs c env args) r.rhs := by
  unfold idFirst at ok
  split at ok <;> first | contradiction | (rename_i eqh; cases eqh)
  all_goals
    try change r ∈ rulesBindingList at mem
    try change r ∈ rulesLexicalBinding at mem
    try change r ∈ rulesBindingIdentifier at mem
    try change r ∈ rulesIdentifier at mem
    simp only [rulesBindingList,rulesLexicalBinding,rulesBindingIdentifier,rulesIdentifier,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (rfl | rfl | rfl) <;> first | exact ok | exact True.intro |
      exact False.elim (Bool.false_ne_true (ok.symm.trans (enabled .Pattern true (by simp))))

private theorem id_excluded (d : Reaches c t rest env parent body before role gap kind)
    (prev : Previous p) (empty : before = []) (ok : idFirst c env body)
    (target : wanted mode (t.text.map Fin.val) kind = true) : False := by
  induction d with
  | word eq =>
    rw [eq] at target
    unfold idFirst at ok
    split at ok <;> first | contradiction | (rename_i eqh; cases eqh)
    all_goals cases mode <;> contradiction
  | token =>
    unfold idFirst at ok
    split at ok <;> first | contradiction | (rename_i eqh; cases eqh)
    all_goals cases mode <;> contradiction
  | prior past _ _ =>
    obtain ⟨ok1,ok2⟩ := id_nonempty (mode := mode) ok
    obtain ⟨past⟩ := past
    have e := (List.append_eq_nil_iff.mp empty).1
    have h := (ends past (by simpa using ok1) prev rfl mode).1 e
    simp [edges,ok2] at h
  | call mem enabled _ _ ih => exact ih empty (id_call ok mem enabled) target
  | take | restricted => contradiction

theorem reached (d : Reaches c t rest env parent body before role gap kind)
    (ok : body.all syntaxAtoms = true) (prev : Previous p)
    (target : wanted mode (t.text.map Fin.val) kind = true)
    (good : Safe c env (t::rest) mode p body before)
    (clean : Clean p before) : Reached mode gap p before (edges mode body) := by
  induction d with
  | word matchWord =>
    rw [←matchWord]
    simp [Reached,edges,atom,target]
  | token =>
    simp only [wanted] at target
    simp [Reached,edges,atom,wanted,target]
  | @prior env a part suffix _ body _ _ _ past next ih =>
    obtain ⟨ok1,ok2⟩ := Bool.and_eq_true_iff.mp ok
    have more : Safe c env (t::rest) mode p body suffix := by
      rcases good with strict | ⟨relaxed,guard⟩
      · exact .inl (Bool.and_eq_true_iff.mp strict).2
      · exact .inr ⟨(Bool.and_eq_true_iff.mp relaxed).2,fun same h => guard same (.next past h)⟩
    have sec := ih ok2 target more (fun eq => Control.suffix_clear (clean eq))
    obtain ⟨past⟩ := past
    have prim : Ends p (atom mode a) part := by
      have h := ends past (by simpa using ok1) prev (part := part) rfl mode
      simpa [Ends,edges] using h
    constructor
    · intro empty
      obtain ⟨x,y⟩ := List.append_eq_nil_iff.mp empty
      have second := sec.1 y
      refine ⟨by simp [edges,prim.1 x,second.1],?_⟩
      intro restricted
      simp [edges,prim.1 x,second.2 restricted]
    · intro last restrict
      cases suffix with
      | cons =>
        exact sec.2 (by simpa [List.getLast?_append] using last) restrict
      | nil =>
        have left := prim.2 (by simpa using last)
        have right := sec.1 rfl
        have cross : ¬ (!(atom mode a).last ||
            !(if mode then (edges mode body).gap else (edges mode body).first)) = true := by
          cases mode
          · simp [left,right.1]
          · simp [left,right.2 (restrict rfl)]
        rcases good with strict | ⟨relaxed,guard⟩
        · have h := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp strict).1).resolve_left cross
          contradiction
        · have h := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp relaxed).1).resolve_left cross
          have edge := (Bool.and_eq_true_iff.mp h).2
          unfold Control.paren at edge
          split at edge <;> try contradiction
          obtain ⟨x,eq,word⟩ := Notation.word_iff.mp ⟨past⟩
          have only := List.append_cancel_right (show _ = [x] ++ _ from eq)
          simp [only] at last
          subst p
          apply guard word
          rw [only,List.append_nil]
          exact .stop word
  | take _ ih =>
    have a := (Bool.and_eq_true_iff.mp ok).1
    have sub := ih (by simpa [syntaxAtoms] using a) target (.inl (by simp [disjoint,edges])) clean
    apply sub.mono <;> simp [edges,atom] <;> grind
  | @call _ r env args before _ _ _ _ _ rule _ _ path ih =>
    have syn := (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨fit,dist⟩ := valid syn rule mode
    have safe : Safe c (bindArgs c env args) (t::rest) mode p r.rhs before := by
      obtain ⟨basic,extra⟩ := Bool.and_eq_true_iff.mp dist
      rcases Bool.or_eq_true_iff.mp extra with full | headed
      · exact .inl full
      · exact .inr ⟨basic,fun eq ended => Bool.false_ne_true ((clean eq).symm.trans
          (Control.possible_of_guarded ended (Bool.and_eq_true_iff.mp (syntax_rule syn rule)).1 headed))⟩
    have sub := ih (Bool.and_eq_true_iff.mp (syntax_rule syn rule)).1 target safe clean
    apply (sub.extend fit).mono <;> simp [edges,atom] <;> grind
  | @restricted _ _ a _ _ bs first ih =>
    have aOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
    have sub := ih (by simpa using aOk) target (.inl (by simp [disjoint,edges])) clean
    have f := (sub.1 rfl).1
    simp [edges] at f
    have notBinding : binding (a :: bs) = false := by
      unfold binding
      split <;> try rfl
      rename_i eqh
      cases eqh
      exact False.elim (id_excluded first prev rfl rfl target)
    simp [Reached,edges,atom,noLT,f,notBinding]


/-- A sufficient context test for ruling out regexp literals. A right
bracket works even in a control statement. For a right parenthesis
we leave prefixes containing a possible control header to the oracle. -/
def divisionBefore (before : @& Stream) : Bool :=
  before.getLast?.any fun p =>
    let text := p.text.map Fin.val
    candidate text && (text != [41] || !Control.possible before)

theorem division_before (syn : syntactic goal = true) (h : divisionBefore before) :
    ¬ permits c goal args before .RegularExpressionLiteral := by
  unfold divisionBefore at h
  cases last : before.getLast? with
  | none => simp [last] at h
  | some p =>
    rw [last] at h
    obtain ⟨previous,extra⟩ := Bool.and_eq_true_iff.mp h
    have clean : Clean p before := by
      intro eq
      simpa only [eq,bne_self_eq_false,Bool.false_or,Bool.not_eq_true'] using extra
    rintro ⟨_,_,_,d⟩
    exact (reached d (by simpa [syntaxAtoms] using syn) (p := p) previous (mode := false) rfl
      (.inl (by simp [disjoint,edges])) clean).2 last (by simp)

private theorem optional (d : Reaches c t rest env parent (a :: body) before role false kind) :
    Reaches c t rest env parent (.opt a :: body) before role false kind := by
  cases d with
  | word h => exact .take (.word h)
  | token h => exact .take (.token h)
  | take h => exact .take (.take h)
  | call r e chk h => exact .take (.call r e chk h)
  | prior past next =>
    obtain ⟨past⟩ := past
    exact .prior ⟨.take past⟩ next

private theorem prefixCheck (validRule : syntaxRule nt r = true)
    (matched : Derivation c (productions c) env r.rhs ((before ++ t :: after) ++ rest) rest)
    (check : r.check.holds c (spelling (before ++ t :: after)) = true) :
    acceptsPrefix c env r before t (after ++ rest) := by
  have good := (Bool.and_eq_true_iff.mp validRule).2
  unfold acceptsPrefix
  cases h : r.check <;> rw [h] at good <;> try contradiction
  · trivial
  · have shape := (Bool.and_eq_true_iff.mp good).2
    split at shape <;> try contradiction
    rename_i eq
    have emp : after = [] := by
      rw [eq] at matched
      generalize heq : (before ++ t :: after) ++ rest = ts at matched
      cases matched with
      | @token _ _ _ _ _ _ x _ next =>
        cases next
        have one : before ++ t :: after = [x] := List.append_cancel_right heq
        have len := congrArg List.length one
        simp at len
        exact List.length_eq_zero_iff.mp (by omega)
    subst after
    rw [h] at check
    exact ⟨by simpa using Nonempty.intro matched,check⟩

private theorem prefixPath (d : Derivation c (productions c) env body ts rest)
    (ok : body.all syntaxAtoms = true) (parent : SemicolonRole)
    (split : ts = before ++ t :: (after ++ rest)) :
    ∃ role kind, Reaches c t (after ++ rest) env parent body before role false kind := by
  induction d generalizing before after parent with
  | done =>
    have len := congrArg List.length split
    simp only [List.length_append,List.length_cons] at len
    omega
  | @word _ _ _ _ _ x text next ih =>
    cases before with
    | nil => cases split; exact ⟨_,_,.word text⟩
    | cons =>
      cases split
      obtain ⟨_,_,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 parent rfl
      exact ⟨_,_,.prior (part := [x]) ⟨.word text .done⟩ path⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    cases before with
    | nil => cases split; exact ⟨_,_,.token ⟨lex⟩⟩
    | cons =>
      cases split
      obtain ⟨_,_,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 parent rfl
      exact ⟨_,_,.prior (part := [x]) ⟨.token lex .done⟩ path⟩
  | skip _ ih =>
    obtain ⟨_,_,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 parent split
    exact ⟨_,_,.prior (part := []) ⟨.skip .done⟩ path⟩
  | take _ ih =>
    obtain ⟨_,_,path⟩ := ih ok parent split
    exact ⟨_,_,optional path⟩
  | look test _ ih =>
    obtain ⟨_,_,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 parent split
    rw [split] at test
    exact ⟨_,_,.prior (part := []) ⟨.look test .done⟩ path⟩
  | noLT same _ ih =>
    obtain ⟨_,_,path⟩ := ih (Bool.and_eq_true_iff.mp ok).2 parent split
    rw [split] at same
    exact ⟨_,_,.prior (part := []) ⟨.noLT same .done⟩ path⟩
  | @call nt r env args part tail body rest member enabled sub check next inner later =>
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.append_eq_append_iff.mp split with ⟨front,eq,suf⟩|⟨middle,eq,suf⟩
    · subst before
      obtain ⟨_,_,path⟩ := later more parent suf
      subst tail
      exact ⟨_,_,.prior (part := part) ⟨.call member enabled sub check .done⟩ path⟩
    · cases middle with
      | nil =>
        subst part
        rw [List.append_nil] at sub check
        obtain ⟨_,_,path⟩ := later more parent (before := []) suf.symm
        rw [←List.append_nil before]
        simp at suf
        subst tail
        exact ⟨_,_,.prior (part := before) ⟨.call member enabled sub check .done⟩ path⟩
      | cons x xs =>
        have rule := syntax_rule syn member
        obtain ⟨rfl,rem⟩ := List.cons.inj suf
        subst part
        rw [rem]
        obtain ⟨_,_,path⟩ := inner (Bool.and_eq_true_iff.mp rule).1 (childRole parent nt)
          (before := before) (after := xs) (by simp)
        exact ⟨_,_,.call member enabled (prefixCheck rule sub check) path⟩
  | chars | char => contradiction

/-- Every token in a full syntactic derivation is allowed at its actual
position. In particular ASI cannot reject it as an offending token. -/
theorem allowedOfParse (syn : syntactic goal = true)
    (d : Parse c goal args (before ++ t :: after)) :
    allowed c goal args before t after := by
  obtain ⟨role,kind,path⟩ := prefixPath d (by simpa [syntaxAtoms] using syn) .other
    (before := before) (t := t) (after := after) (by simp)
  exact ⟨role,false,kind,by simpa [atToken] using path⟩

end Ecma262.Grammar.ASI.Operands
