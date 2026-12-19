import Ecma262.Grammar.ParseFailure.First
import Ecma262.Grammar.SupplementalFailure
import Checks.Refinement

namespace Checks.SupplementalFailure
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Supplemental Checks.Refinement

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem shortGrouping (ts : Grammar.Stream) (env : Env) (cover : Node)
    (sym : cover.symbol = some .CoverParenthesizedExpressionAndArrowParameterList)
    (short : cover.span.length < 3) :
    Exhausted {} (.production .PrimaryExpression ts env [cover]) := by
  intro tree h
  generalize eq : Node.production .PrimaryExpression ts env [cover] = raw at h
  cases h <;> try solve | cases eq
  case unchanged =>
    subst_vars
    refine ⟨[],⟨0,cover,.ParenthesizedExpression,arrowArgs env⟩,.here ?_⟩
    simp [request,sym]
  case production below =>
    cases eq
    cases below with
    | cons hd tl =>
      cases tl
      rename_i child
      refine ⟨[],⟨0,child,.ParenthesizedExpression,arrowArgs env⟩,.here ?_⟩
      simp [request,← hd.symbol,sym]
  case grouping parse _ =>
    cases eq
    have bound := grouping_length parse
    exact False.elim (Nat.not_le.mpr short bound)
  case assignment ctx _ _ _ =>
    rcases Node.production.inj eq with ⟨rfl,_,_,_⟩
    simp [assignmentContext] at ctx

theorem emptyGrouping : Exhausted {} (root emptyCover) :=
  shortGrouping [lp,rp] plain ((root emptyCover).children.head (by decide +kernel))
    rfl (by decide +kernel)

theorem awaitLine (c : Config) (t : Token) (line : t.lineBefore = true)
    (env : Env) (sub : List Node) (bindings semi : Node) (ts : Grammar.Stream) :
    let cover := Node.production .CoverAwaitExpressionAndAwaitUsingDeclarationHead
      [awaitToken,t] env sub
    Exhausted c (.production .AwaitUsingDeclaration ts plain [cover,bindings,semi]) := by
  intro cover tree h
  have sym : cover.symbol = some .CoverAwaitExpressionAndAwaitUsingDeclarationHead := rfl
  generalize eq : Node.production .AwaitUsingDeclaration ts plain [cover,bindings,semi] = raw at h
  cases h <;> try solve | cases eq
  case unchanged =>
    subst_vars
    exact ⟨[],⟨0,cover,.AwaitUsingDeclarationHead,[]⟩,.here rfl⟩
  case production below =>
    cases eq
    cases below with
    | cons hd tl =>
      rename_i child _
      cases tl with
      | cons _ tl =>
        cases tl with
        | cons _ tl =>
          cases tl
          refine ⟨[],⟨0,child,.AwaitUsingDeclarationHead,[]⟩,.here ?_⟩
          simp [request,← hd.symbol,sym]
  case awaitUsing parse _ =>
    cases eq
    exact False.elim (no_await_using_newline c t line ⟨parse⟩)
  case assignment ctx _ _ _ =>
    rcases Node.production.inj eq with ⟨rfl,_,_,_⟩
    simp [assignmentContext] at ctx

open Checks.ASI.SourceCheck
def identX : Token := ⟨[120],false,[32]⟩
def eqTok : Token := {text := [61]}
def semi : Token := {text := [59]}
def use (line : Bool) : Token := ⟨usingToken.text,line,[if line then 10 else 32]⟩
def stmt (line : Bool) := [awaitToken,use line,identX,eqTok,thisToken,semi]

def usingName : Name usingToken.text :=
  longer (longer (longer (longer (letter 117 rfl) 115 rfl) 105 rfl) 110 rfl) 103 rfl

/-- Both `await using x=this;` and `await\nusing x=this;` fit the
generalized production. Only the former admits the supplemental head. -/
def awaiting (line : Bool) : Parse {} .AwaitUsingDeclaration [] (stmt line) := by
  refine Derivation.call (part := stmt line) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [awaitToken,use line]) (ts := [identX,eqTok,thisToken,semi])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word (t := awaitToken) rfl ?_) rfl (.noLT rfl ?_)
  · iterate 5 refine Derivation.call (part := [use line]) (ts := [identX,eqTok,thisToken,semi])
                  (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [use line]) (ts := [identX,eqTok,thisToken,semi])
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := [use line]) (ts := [identX,eqTok,thisToken,semi])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [use line]) (ts := [identX,eqTok,thisToken,semi])
      (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp) ?_ rfl .done
    exact .token (t := use line) (usingName .done) .done
  · refine Derivation.call (part := [identX,eqTok,thisToken]) (ts := [semi])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
    refine Derivation.call (part := [identX,eqTok,thisToken]) (ts := [semi])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [identX]) (ts := [eqTok,thisToken,semi])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.take ?_)
    · refine Derivation.call (part := [identX]) (ts := [eqTok,thisToken,semi])
        (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp) ?_ rfl .done
      exact .token (t := identX) (letter 120 rfl .done) .done
    · refine Derivation.call (part := [eqTok,thisToken]) (ts := [semi])
        (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word (t := eqTok) rfl ?_) rfl .done
      iterate 20 refine Derivation.call (part := [thisToken]) (ts := [semi])
                    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
      exact .word (t := thisToken) rfl .done

theorem newline_rejected : Exhausted {} (root (awaiting true)) := by
  exact awaitLine {} (use true) rfl _ _ _ _ _

theorem sameLine_accepted : ¬ Exhausted {} (root (awaiting false)) := by
  intro failed
  apply exhausted_iff.mp failed
  refine ⟨.production .AwaitUsingDeclaration (stmt false) plain
    [root awaitUsingHead,(root (awaiting false)).children[1],.terminal [semi]],?_,rfl⟩
  exact await_using_refinement _ _ _ _ _

def lbracket : Token := { text := [91] }
def rbracket : Token := { text := [93] }
def nested := [lbracket,lb,rb,rbracket]

def arrayTarget : Parse {} .DestructuringAssignmentTarget [] nested := by
  iterate 4 refine Derivation.call (part := nested) (ts := []) (r := ⟨[],_,.always⟩)
              (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := nested) (ts := [])
    (r := ⟨[],[.call .ArrayLiteral [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := nested) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := lbracket) rfl ?_) rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip ?_) rfl (.word (t := rbracket) rfl .done)
  iterate 19 refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
                (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket])
    (r := ⟨[],[.call .ObjectLiteral [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := lb) rfl (.word (t := rb) rfl .done)

def arrayPattern : Parse {} .AssignmentPattern (arrowArgs plain) nested := by
  refine Derivation.call (part := nested) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := nested) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := lbracket) rfl ?_) rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rbracket) rfl .done)
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip ?_) rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  iterate 3 refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
              (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket])
    (r := ⟨[],[.call .ObjectLiteral [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [rbracket]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := lb) rfl (.word (t := rb) rfl .done)

def outerLhs : Node := (root arrayTarget).children.head (by decide +kernel)
def halfway := Node.production .DestructuringAssignmentTarget nested plain [root arrayPattern]

theorem outer_only : Refines {} (root arrayTarget) halfway :=
  .assignment (nt := .DestructuringAssignmentTarget) (env := plain) (before := []) (after := [])
    outerLhs rfl rfl arrayPattern .unchanged .nil

def innerLhs : Node :=
  halfway.children[0].children[0].children[1].children[0].children[0].children[0].children[0]

theorem nested_pending :
    Pending halfway [0,0,1,0,0,0]
      ⟨0,innerLhs,.AssignmentPattern,arrowArgs plain⟩ := by
  iterate 6 refine .childAt rfl ?_
  exact .here rfl

def fullyResolved : Node :=
  let layer (nt : NT) (depth : Nat) (children : List Node) :=
    let base := bindArgs {} (fun _ => false) (arrowArgs plain)
    let next (e : Env) := bindArgs {} e [.pass .Yield,.pass .Await]
    Node.production nt (children.flatMap Node.span) (Nat.repeat next depth base) children
  let target := layer .DestructuringAssignmentTarget 5 [root patternParse]
  let element := layer .AssignmentElement 4 [target]
  let list := layer .AssignmentElementList 2 [layer .AssignmentElisionElement 3 [element]]
  let array := layer .ArrayAssignmentPattern 1 [.terminal [lbracket],list,.terminal [rbracket]]
  branch .DestructuringAssignmentTarget [layer .AssignmentPattern 0 [array]]

theorem asPattern : FullyRefines {} (root arrayTarget) fullyResolved := by
  refine ⟨?_,rfl⟩
  refine .assignment (nt := .DestructuringAssignmentTarget) (env := plain) (before := []) (after := [])
    outerLhs rfl rfl arrayPattern ?_ .nil
  refine .production (.cons ?_ .nil)
  refine .production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))
  iterate 3 refine .production (.cons ?_ .nil)
  exact .assignment (nt := .DestructuringAssignmentTarget) (env := _) (before := []) (after := [])
    innerLhs rfl rfl patternParse .unchanged .nil

/-- A residual request in one partial refinement cannot reject a
different refinement that successfully discharges both obligations. -/
theorem array_choice :
    fullyRefined halfway = false ∧ ¬ Exhausted {} (root arrayTarget) := by
  exact ⟨nested_pending.incomplete,fun bad => exhausted_iff.mp bad ⟨_,asPattern⟩⟩

theorem spans (mask : List Bool) :
    fullyRefined (ASI.restoreSpans mask halfway) = false ∧
    fullyRefined (ASI.restoreSpans mask fullyResolved) = true := by
  rw [ASI.fullyRefined_restore,ASI.fullyRefined_restore]
  exact ⟨nested_pending.incomplete,asPattern.complete⟩

open Checks.ASI in
theorem source :
    runtimeCoversReady (ASI.restoreSpans [false,true] (root script)) = true ∧
    ¬ (ParseFailure {} .Script [] debuggerToken.text ∨
      Grammar.SupplementalFailure {} .Script [] debuggerToken.text) := by
  refine ⟨source_refined.ready,?_⟩
  rw [rejection_iff_no_refined_tree]
  exact fun bad => bad ⟨_,source_refined.derivation.refinedOfComplete source_refined.complete⟩

namespace SourceRejection
open Grammar.ParseFailure Grammar.ASI

/-- All alternatives of each listed nonterminal exclude a leading
parenthesis. The two closure proofs check every production. -/
def excluded : List NT := [
  .WhiteSpace, .LineTerminator, .Comment, .HashbangComment, .HTMLCloseComment,
  .MultiLineComment, .SingleLineComment, .WhiteSpaceSequence, .SingleLineDelimitedCommentSequence,
  .SingleLineDelimitedComment, .DivPunctuator, .RightBracePunctuator, .TemplateSubstitutionTail,
  .TemplateMiddle, .TemplateTail, .OptionalChainingPunctuator, .PrivateIdentifier, .Template,
  .IdentifierName, .IdentifierStart, .IdentifierStartChar, .UnicodeIDStart, .Identifier,
  .IdentifierReference, .Literal, .ArrayLiteral, .ObjectLiteral, .FunctionExpression,
  .ClassExpression, .GeneratorExpression, .AsyncFunctionExpression, .AsyncGeneratorExpression,
  .RegularExpressionLiteral, .TemplateLiteral, .NullLiteral, .BooleanLiteral, .NumericLiteral,
  .StringLiteral, .NoSubstitutionTemplate, .SubstitutionTemplate, .DecimalLiteral,
  .DecimalBigIntegerLiteral, .NonDecimalIntegerLiteral, .LegacyOctalIntegerLiteral, .TemplateHead,
  .DecimalIntegerLiteral, .NonZeroDigit, .BinaryIntegerLiteral, .OctalIntegerLiteral,
  .HexIntegerLiteral, .DecimalDigit, .NonOctalDecimalIntegerLiteral]

theorem excludesOpening : Closed {} excluded 40 := by decide +kernel
theorem excludesClosing : Closed {} excluded 41 := by decide +kernel

/-- At every lexical goal an opening parenthesis must be one complete
token. The list covers the rule chain to OtherPunctuator. -/
def single : List NT := [.InputElementDiv,.InputElementRegExp,.InputElementRegExpOrTemplateTail,
  .InputElementTemplateTail,.InputElementHashbangOrRegExp,.CommonToken,.Punctuator,.OtherPunctuator]

def one : List Atom → Bool
  | [.call nt _] => single.contains nt
  | [.chars [_]] => true
  | _ => false

theorem onlyOne : single.all (fun nt => (productions {} nt).all
    fun r => excludesFirst excluded 40 r.rhs || one r.rhs) = true := by decide +kernel

theorem singleLength (d : Derivation {} (productions {}) env body ts rest)
    (short : one body) (first : ts = t :: tail) (text : t.text = 40 :: suffix) :
    ts.length = rest.length + 1 := by
  induction d with
  | @chars spelling _ body ts _ ps h next ih =>
    cases body <;> cases spelling <;> simp only [one] at short <;> try contradiction
    rename_i first rest
    cases rest <;> try contradiction
    cases next
    have len := congrArg List.length h
    simp only [List.length_map,List.length_cons,List.length_nil] at len
    simp [input,len,Nat.add_comm]
  | call rule _ sub _ next ih _ =>
    cases next <;> try contradiction
    have good := List.all_eq_true.mp onlyOne _ (List.contains_iff_mem.mp short)
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp good _ rule) with bad|s
    · exact False.elim (Closed.noStart excludesOpening sub bad first text)
    · exact ih s first
  | _ => contradiction

theorem openingLength (g : Goal) (h : lexical {} g.nt [40,41] rest) : rest.length = 1 := by
  obtain ⟨p⟩ := h
  have len := singleLength p (by cases g <;> decide +kernel) (t := ⟨[40],false,[]⟩)
    (tail := input [41]) (suffix := []) rfl rfl
  simpa [input] using len.symm

theorem paren (g : Goal) (p : CodePoint) (rest : Source) (ok : p = 40 ∨ p = 41) :
    lexical {} g.nt (p :: rest) rest := by
  have common : Rule.mk [] [.call .CommonToken []] .always ∈ productions {} g.nt := by
    cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  refine ⟨Derivation.call (part := input [p]) (ts := input rest) common (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  have punct : Rule.mk [] [.chars [p.val]] .always ∈ productions {} .OtherPunctuator := by
    rcases ok with rfl|rfl
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
  exact Derivation.call (part := input [p]) (ts := input rest) punct (by simp)
    (.chars (ps := [p]) (ts := input rest) rfl .done) rfl .done

theorem firstToken (g : Goal) : Longest {} g [40,41] [40] [41] := by
  refine ⟨rfl,by decide,paren g 40 [41] (.inl rfl),fun rest rec => ?_,?_⟩
  · simp [openingLength g rec]
  · intro num
    exact False.elim (Closed.noLexical excludesOpening (nt := .NumericLiteral)
      (tail := [41]) (by decide) num)

theorem lastToken (g : Goal) : Longest {} g [41] [41] [] := by
  refine ⟨rfl,by decide,paren g 41 [] (.inr rfl),fun _ _ => Nat.zero_le _,?_⟩
  intro num
  exact False.elim (Closed.noLexical excludesClosing (nt := .NumericLiteral)
    (tail := []) (by decide) num)

theorem noTrivia {p : CodePoint} (closed : Closed {} excluded p) :
    ¬trivia {} (p :: tail) rest := by
  intro h
  rcases h with h|h|h|h|h <;> exact Closed.noLexical closed (by decide) h

/-- No choice of lexical goal has to be assumed. All goal combinations
agree on these two input elements. -/
theorem contextAt (before : Grammar.Stream) :
    ∃ r tail, lexicalContext {} .PrimaryExpression [] before false r tail := by
  classical
  exact ⟨decide (permits {} .PrimaryExpression [] before .RegularExpressionLiteral),
    decide (permits {} .PrimaryExpression [] before .TemplateMiddle ∨
      permits {} .PrimaryExpression [] before .TemplateTail),
    .inr ⟨decide_eq_true_iff,decide_eq_true_iff⟩⟩

theorem primary :
    ∃ tree, TextDerivation {} .PrimaryExpression [] [40,41] tree := by
  obtain ⟨r1,tail1,c1⟩ := contextAt []
  obtain ⟨r2,tail2,c2⟩ := contextAt [lp]
  refine ⟨_,.asi (.parsed (gs := [(r1,tail1),(r2,tail2)]) (original := [lp,rp])
    (marks := [false,false]) ?_ emptyCover ?_ .unchanged)⟩
  · exact .emit (inserted := false) (marks := [false]) c1 (by simp) (firstToken _)
      (noTrivia excludesOpening) (.emit (inserted := false) (marks := []) c2
       (by simp) (lastToken _) (noTrivia excludesClosing) (.eof (.inl rfl)))
  · exact .copy (Checks.ASI.same_line _ _ _ _ _ rfl)
      (.copy (Checks.ASI.same_line _ _ _ _ _ rfl) .finish)

theorem tokens (scan : Scan {} false [] gs [40,41] original) : original = [lp,rp] := by
  cases scan with
  | discard _ skip _ => exact False.elim (noTrivia excludesOpening skip)
  | emit step _ next =>
    obtain ⟨rfl,rfl⟩ := (firstToken _).unique step
    cases next with
    | discard _ skip _ => exact False.elim (noTrivia excludesClosing skip)
    | emit step _ next =>
      obtain ⟨rfl,rfl⟩ := (lastToken _).unique step
      cases next with
      | endOfInput => rfl
      | discard step _ _ | emit step _ _ =>
        exact False.elim (step.nonempty (List.append_eq_nil_iff.mp step.parts.symm).1)

theorem noASI (s : Steps {} .PrimaryExpression [] [] [lp,rp] augmented marks rs) :
    augmented = [lp,rp] := by
  cases s with
  | insert site _ => cases site <;> simp [lp,afterRightParen,insertSemicolon] at *
  | copy _ next =>
    cases next with
    | insert site _ => cases site <;> simp [lp,rp,afterRightParen,insertSemicolon] at *
    | copy _ ending =>
      cases ending with
      | finish => rfl
      | eof bad _ => exact False.elim (bad ⟨emptyCover⟩)

private theorem coverShape (d : Derivation {} (productions {}) env
    [.call .CoverParenthesizedExpressionAndArrowParameterList args] ts []) :
    ∃ e xs, d.forest =
      [.production .CoverParenthesizedExpressionAndArrowParameterList ts e xs] := by
  cases d with
  | call _ _ _ _ tail => cases tail; simp [Derivation.forest]

theorem allGroupings (p : Parse {} .PrimaryExpression [] [lp,rp]) :
    Exhausted {} (root p) := by
  generalize eq : [lp,rp] = ts at p
  cases p with
  | call rule _ sub _ next =>
    cases next
    simp only [List.append_nil] at eq
    subst_vars
    change _ ∈ rulesPrimaryExpression at rule
    simp only [rulesPrimaryExpression,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try exact False.elim (Closed.noStart excludesOpening sub (by decide +kernel)
      (t := lp) (tail := [rp]) (suffix := []) rfl rfl)

    obtain ⟨e,xs,shape⟩ := coverShape sub
    change Exhausted {} (.production .PrimaryExpression [lp,rp] plain sub.forest)
    rw [shape]
    exact shortGrouping _ _ _ rfl (by change 2 < 3; decide)

/-- Exact source rejection, quantifying over all possible lexical goals,
ASI placements, primary derivations and supplemental replacement parses. -/
theorem emptyParentheses : Grammar.SupplementalFailure {} .PrimaryExpression [] [40,41] := by
  refine ⟨primary,?_⟩
  intro _ original _ augmented lex parse steps
  have eq : original = [lp,rp] := tokens lex.scan
  subst original
  have eq := noASI steps
  subst augmented
  exact allGroupings parse

end SourceRejection
end Checks.SupplementalFailure
