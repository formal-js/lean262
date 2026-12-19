module

public import Ecma262.Grammar.ASI.Examples.Block
public import Ecma262.Grammar.ASI.Examples.Headers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Examples
open LexicalAudit Operands

/-- A no-LineTerminator annotation acts at the precise input position
of its following symbol. Trivia is retained on the following token. -/
theorem noLineTerminator :
    Derives c env (.noLT :: body) (t :: ts) rest ↔
    t.lineBefore = false ∧ Derives c env body (t :: ts) rest := by
  constructor
  · rintro ⟨d⟩
    cases d with
    | noLT ok tail => exact ⟨by simpa [sameLine] using ok,⟨tail⟩⟩
  · rintro ⟨ok,⟨tail⟩⟩
    exact ⟨.noLT (by simp [sameLine,ok]) tail⟩

/-- Heads of the restricted alternatives displayed in the explanatory
note in §12.10.1. The reference here is the grammar in the pinned text. -/
def note : List NT := [
  .UpdateExpression,.UsingDeclaration,.ContinueStatement,.BreakStatement,.ReturnStatement,
  .ThrowStatement,.YieldExpression,.ArrowFunction,.AsyncFunctionDeclaration,
  .AsyncFunctionExpression,.AsyncMethod,.AsyncGeneratorDeclaration,.AsyncGeneratorExpression,
  .AsyncGeneratorMethod,.AsyncArrowFunction,.AsyncArrowHead]

/-- The normative productions include restrictions absent from the note.
The two-annotation for declaration accounts for two distinct sites. -/
def additional : List NT := [.AwaitUsingDeclaration,.AwaitUsingDeclarationHead,.ForDeclaration]

def siteCount : NT → Nat
  | .UpdateExpression | .YieldExpression | .AsyncFunctionDeclaration
  | .AsyncGeneratorDeclaration => 2
  | .ForDeclaration | .AsyncArrowFunction => 3
  | .UsingDeclaration | .AwaitUsingDeclaration | .AwaitUsingDeclarationHead
  | .ContinueStatement | .BreakStatement | .ReturnStatement | .ThrowStatement | .ArrowFunction
  | .AsyncFunctionExpression | .AsyncMethod | .AsyncGeneratorExpression | .AsyncGeneratorMethod
  | .AsyncArrowHead => 1
  | _ => 0

/-- Lookahead tests contain their own annotations. They affect the
lookahead Boolean, not the consumption of the following grammar symbol. -/
private def marker : Atom → Bool
  | .noLT => true
  | _ => false

def count (rules : List Rule) :=
  ((rules.flatMap Rule.rhs).filter marker).length

def TerminalOrCall : Atom → Bool
  | .word _ | .call .. | .token .. => true
  | _ => false

private def validSymbol : Atom → Bool
  | .noLT => false
  | .opt a => validSymbol a
  | _ => true

private def anchored (prev : Bool) : List Atom → Bool
  | [] => true
  | .noLT :: rest => prev && rest.head?.any TerminalOrCall && anchored false rest
  | a :: rest => validSymbol a && anchored (TerminalOrCall a) rest

private def valid (c : Config) (nt : NT) :=
  let rs := productions c nt
  count rs == siteCount nt && ((0 < siteCount nt) == (note ++ additional).contains nt) &&
    rs.all (fun r => anchored false r.rhs)

private def closed (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all
      (fun k => valid c (NT.ofNat k))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem verified (c : Config) : closed c := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem checked (c : Config) (syn : syntactic nt = true) : valid c nt := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp (verified c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at h
  exact h

/-- Complete inventory for both the main and Annex B syntax tables,
including each additional restricted production in the normative grammar. -/
theorem restrictedInventory (c : Config) (syn : syntactic nt = true) :
    count (productions c nt) = siteCount nt ∧
    ((∃ r ∈ productions c nt, Atom.noLT ∈ r.rhs) ↔ nt ∈ note ++ additional) := by
  have check := (Bool.and_eq_true_iff.mp (checked c syn)).1
  simp only [Bool.and_eq_true,beq_iff_eq] at check
  refine ⟨check.1,?_⟩
  have presence : (0 < count (productions c nt)) ↔ nt ∈ note ++ additional := by
    rw [check.1,←List.contains_iff_mem,←check.2]
    simp
  rw [← presence]
  have isMarker : ∀ a, marker a = true ↔ a = .noLT := by
    intro a
    cases a <;> simp [marker]
  simp only [count,List.length_pos_iff_exists_mem,List.mem_filter,isMarker,
    List.mem_flatMap]
  constructor
  · rintro ⟨r,m,h⟩
    exact ⟨_,⟨_,m,h⟩,rfl⟩
  · rintro ⟨x,⟨r,m,h⟩,rfl⟩
    exact ⟨r,m,h⟩

private theorem positioned (pre : List Atom)
    (h : anchored prev (pre ++ .noLT :: rest) = true) :
    (pre.getLast?.any TerminalOrCall = true ∨ pre = [] ∧ prev = true) ∧
    rest.head?.any TerminalOrCall = true := by
  induction pre generalizing prev with
  | nil =>
    simp only [List.nil_append,anchored,Bool.and_eq_true] at h
    exact ⟨.inr ⟨rfl,h.1.1⟩,h.1.2⟩
  | cons a pre ih =>
    have tail : anchored (TerminalOrCall a) (pre ++ .noLT :: rest) = true := by
      cases a <;> exact (Bool.and_eq_true_iff.mp h).2
    obtain ⟨before,after⟩ := ih tail
    refine ⟨.inl ?_,after⟩
    cases pre with
    | nil => exact (before.resolve_left (by simp)).2
    | cons => simpa using before

/-- Each direct site is between two terminals or nonterminals, the
shape required by the restricted-token branch of the ASI relation. -/
theorem sitePosition (syn : syntactic nt = true) (mem : r ∈ productions c nt)
    (site : r.rhs = pre ++ .noLT :: rest) :
    pre.getLast?.any TerminalOrCall = true ∧ rest.head?.any TerminalOrCall = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked c syn)).2 _ mem
  rw [site] at h
  obtain ⟨before,after⟩ := positioned pre h
  exact ⟨before.resolve_right (by simp),after⟩


/-- The restricted and shorter productions referred to in
§12.10.3.2.1, retaining the async function parameter changes. -/
inductive OptionalForm where
  | increment | decrement | continueLabel | breakLabel | returnValue
  | yieldValue | yieldStar | asyncDecl | asyncDefault | asyncExpr | asyncMethod

structure Alternatives where
  owner : NT
  guard : List (Param × Bool)
  left : Atom
  right : Atom
  tail : List Atom
  shorter : NT
  body : List Atom

namespace OptionalForm
private def ya := [Argument.pass .Yield,.pass .Await]
private def ordinary := [Argument.off .Yield,.off .Await]
private def async := [Argument.off .Yield,.on .Await]
private def assign := Atom.call .AssignmentExpression [.pass .In,.on .Yield,.pass .Await]
private def asyncHead := Atom.word [97,115,121,110,99]
private def fn := Atom.word [102,117,110,99,116,105,111,110]
private def method := Atom.call .ClassElementName ya
private def binding := Atom.call .BindingIdentifier ya

private def paramsBody (formal : NT) (isAsync : Bool) : List Atom :=
  [.word [40],.call formal (if isAsync then async else ordinary),.word [41],.word [123],
   if isAsync then .call .AsyncFunctionBody [] else .call .FunctionBody ordinary,.word [125]]

private def post (op : List Nat) : Alternatives :=
  ⟨.UpdateExpression,[],.call .LeftHandSideExpression ya,.word op,[],.UpdateExpression,
   [.call .LeftHandSideExpression ya]⟩

private def labelled (nt : NT) (keyword : List Nat) : Alternatives :=
  ⟨nt,[],.word keyword,.call .LabelIdentifier ya,[.word [59]],nt,[.word keyword,.word [59]]⟩

def alternatives : OptionalForm → Alternatives
  | .increment => post [43,43]
  | .decrement => post [45,45]
  | .continueLabel => labelled .ContinueStatement [99,111,110,116,105,110,117,101]
  | .breakLabel => labelled .BreakStatement [98,114,101,97,107]
  | .returnValue => ⟨.ReturnStatement,[],.word [114,101,116,117,114,110],
      .call .Expression [.on .In,.pass .Yield,.pass .Await],[.word [59]],
      .ReturnStatement,[.word [114,101,116,117,114,110],.word [59]]⟩
  | .yieldValue => ⟨.YieldExpression,[],.word [121,105,101,108,100],assign,[],
      .YieldExpression,[.word [121,105,101,108,100]]⟩
  | .yieldStar => ⟨.YieldExpression,[],.word [121,105,101,108,100],.word [42],[assign],
      .YieldExpression,[.word [121,105,101,108,100]]⟩
  | .asyncDecl => ⟨.AsyncFunctionDeclaration,[],asyncHead,fn,
      binding :: paramsBody .FormalParameters true,.FunctionDeclaration,
      fn :: binding :: paramsBody .FormalParameters false⟩
  | .asyncDefault => ⟨.AsyncFunctionDeclaration,[(.Default,true)],asyncHead,fn,
      paramsBody .FormalParameters true,.FunctionDeclaration,fn :: paramsBody .FormalParameters false⟩
  | .asyncExpr => ⟨.AsyncFunctionExpression,[],asyncHead,fn,
      .opt (.call .BindingIdentifier async) :: paramsBody .FormalParameters true,.FunctionExpression,
      fn :: .opt (.call .BindingIdentifier ordinary) :: paramsBody .FormalParameters false⟩
  | .asyncMethod => ⟨.AsyncMethod,[],asyncHead,method,
      paramsBody .UniqueFormalParameters true,.MethodDefinition,
      method :: paramsBody .UniqueFormalParameters false⟩
end OptionalForm

def Alternatives.long (a : Alternatives) : Rule :=
  ⟨a.guard,a.left :: .noLT :: a.right :: a.tail,.always⟩

def Alternatives.short (a : Alternatives) : Rule :=
  ⟨a.guard,a.body,.always⟩

/-- The alternatives are genuine rules of the supplied language profile.
The shorter form has its own grammar obligations. In particular a change
between async and ordinary functions also changes the Await parameter. -/
theorem optionalProductions (c : Config) (form : OptionalForm) :
    form.alternatives.long ∈ productions c form.alternatives.owner ∧
    form.alternatives.short ∈ productions c form.alternatives.shorter := by
  cases form <;> constructor <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

/-- The longer form cannot cross a line terminator. This holds before
testing any of its following symbols or making an ASI decision. -/
theorem optionalRestricted (form : OptionalForm) (line : t.lineBefore = true) :
    ¬Derives c env form.alternatives.long.rhs.tail (t :: ts) rest := by
  intro h
  have blocked := (noLineTerminator.mp h).1
  exact Bool.false_ne_true (blocked.symm.trans line)

/-- The actual restricted-token test in each listed case. The previous
symbol must match the entire prefix, and the next symbol must admit
the next token in the inherited environment. -/
theorem optionalInsertion (form : OptionalForm)
    (enabled : ∀ p b, (p,b) ∈ form.alternatives.guard →
      bindArgs c (fun _ => false) args p = b)
    (past : Derives c (bindArgs c (fun _ => false) args)
      [form.alternatives.left] (before ++ t :: rest) (t :: rest))
    (first : Reaches c t rest (bindArgs c (fun _ => false) args)
      (childRole .other form.alternatives.owner) [form.alternatives.right] [] position false kind)
    (line : t.lineBefore = true)
    (allowed : role ≠ .emptyStatement ∧ role ≠ .forSeparator) :
    BeforeToken c form.alternatives.owner args before t rest role := by
  refine .restricted ⟨position,kind,?_⟩ ?_
  · refine .call (optionalProductions c form).1 enabled trivial ?_
    rw [←List.append_nil before]
    exact .prior (part := before) (suffix := []) past (.restricted first)
  · simp [insertSemicolon,line,allowed.1,allowed.2]



/-- At an allowed continuation after a line break only a restricted
production can justify inserting a semicolon. The listed punctuation
continuations after a tested operand are never restricted. -/
theorem interestingCases (syn : syntactic goal = true)
    (next : allowed c goal args before t rest) (line : t.lineBefore = true)
    (free : role ≠ .emptyStatement ∧ role ≠ .forSeparator) :
    (BeforeToken c goal args before t rest role ↔ restrictedToken c goal args before t rest) ∧
    (∀ p, Operand p → before.getLast? = some p → Continuation t →
      ¬ BeforeToken c goal args before t rest role) := by
  constructor
  · constructor
    · intro site
      cases site with
      | offending bad _ => exact False.elim (bad next)
      | restricted possible _ => exact possible
    · exact fun possible => .restricted possible (by simp [insertSemicolon,line,free.1,free.2])
  · exact fun _ prev last start => noInsertion syn prev last start next

/-- Consequences for each position of a successful Script parse. The
insertion mask records whether the next token was preceded by a virtual
semicolon. The preceding stream includes all previous insertions. -/
structure Decisions (before : Stream) (t : Token) (rest : Stream)
    (marks : List Bool) (rs : List SemicolonRole) : Prop where
  firstGap : ∀ l a : Token, before = [l,a] → l.text = [123] → a.text = [49] →
    t.text = [50] → t.lineBefore = true ∧ marks.head? = some true
  closeBlock : ∀ l a b : Token, before = [l,a,semi,b] → l.text = [123] → a.text = [49] →
    b.text = [50] → t.text = [125] → marks.head? = some true
  restricted : mandatory {} .Script [] before t rest → marks.head? = some true
  continued : ∀ p, Operand p → before.getLast? = some p → Continuation t →
    allowed {} .Script [] before t rest → marks.head? = some false
  protectedRoles : marks.head? = some true →
    rs.head? ≠ some .emptyStatement ∧ rs.head? ≠ some .forSeparator

/-- The examples in §12.10.2 give consequences for both the original
and the augmented token streams. Merely showing that the proposed
output is grammatical would not establish any of these decisions. -/
theorem exampleCases (parse : Parse {} .Script [] (before ++ output))
    (steps : Steps {} .Script [] before (t :: rest) output marks rs) :
    Decisions before t rest marks rs := by
  cases steps with
  | copy keep next =>
    have ok := allowedOfParse (before := before) (t := t) rfl parse
    constructor
    · rintro l a rfl lb one two
      exact False.elim (Block.secondOffends lb one two ok)
    · rintro l a b rfl lb one two rb
      exact False.elim (Block.braceOffends lb one two rb ok)
    · exact fun m => False.elim (keep m)
    · intros; rfl
    · simp
  | insert site next =>
    constructor
    · rintro l a rfl _ one two
      refine ⟨?_,rfl⟩
      cases site <;> simp [insertSemicolon,afterRightParen,one,two] at * <;> grind
    · intros; rfl
    · intros; rfl
    · intro p prev last start ok
      exact False.elim (noInsertion rfl prev last start ok site)
    · intro _
      simpa using site.permitted

end Ecma262.Grammar.ASI.Examples
