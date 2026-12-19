import Checks.ASI
import Ecma262.Grammar.Contains

namespace Checks.Refinement
open Ecma262 Ecma262.Grammar Ecma262.Grammar.ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def lp : Token := ⟨[40],false,[]⟩
def rp : Token := ⟨[41],false,[]⟩
def awaitToken : Token := ⟨[97,119,97,105,116],false,[]⟩
def usingToken : Token := ⟨[117,115,105,110,103],false,[32]⟩
def asyncToken : Token := ⟨[97,115,121,110,99],false,[]⟩

theorem no_await_using_newline (c : Config) (t : Token) (line : t.lineBefore = true) :
    ¬ Nonempty (Parse c .AwaitUsingDeclarationHead [] [awaitToken,t]) := by
  rintro ⟨p⟩
  obtain ⟨r,mem,⟨d⟩⟩ := Checks.ASI.topRule p
  change r ∈ rulesAwaitUsingDeclarationHead at mem
  simp only [rulesAwaitUsingDeclarationHead,List.mem_singleton] at mem
  subst r
  cases d with
  | word _ next =>
    cases next with
    | noLT same _ => simp [sameLine,line] at same

theorem no_async_head_newline (c : Config) (t : Token) (ts : Stream) (line : t.lineBefore = true) :
    ¬ Nonempty (Parse c .AsyncArrowHead [] (asyncToken :: t :: ts)) := by
  rintro ⟨p⟩
  obtain ⟨r,mem,⟨d⟩⟩ := Checks.ASI.topRule p
  change r ∈ rulesAsyncArrowHead at mem
  simp only [rulesAsyncArrowHead,List.mem_singleton] at mem
  subst r
  cases d with
  | word _ next =>
    cases next with
    | noLT same _ => simp [sameLine,line] at same

/- Certify non-nullability against every generated alternative needed by
Expression. No bound on derivation depth or token lengths is imposed. -/
def consuming : List NT := [
  .Expression, .AssignmentExpression, .ConditionalExpression, .YieldExpression,
  .ArrowFunction, .AsyncArrowFunction, .LeftHandSideExpression, .ShortCircuitExpression,
  .NewExpression, .CallExpression, .OptionalExpression, .LogicalORExpression, .CoalesceExpression,
  .MemberExpression, .CoverCallExpressionAndAsyncArrowHead, .SuperCall, .ImportCall,
  .LogicalANDExpression, .PrimaryExpression, .SuperProperty, .MetaProperty, .BitwiseORExpression,
  .IdentifierReference, .Literal, .ArrayLiteral, .ObjectLiteral, .FunctionExpression,
  .ClassExpression, .GeneratorExpression, .AsyncFunctionExpression, .AsyncGeneratorExpression,
  .TemplateLiteral, .CoverParenthesizedExpressionAndArrowParameterList, .NewTarget, .ImportMeta,
  .BitwiseXORExpression, .Identifier, .SubstitutionTemplate, .BitwiseANDExpression,
  .EqualityExpression, .RelationalExpression, .ShiftExpression, .AdditiveExpression,
  .MultiplicativeExpression, .ExponentiationExpression, .UnaryExpression, .UpdateExpression,
  .CoverAwaitExpressionAndAwaitUsingDeclarationHead]

def needsToken : Atom → Bool
  | .word _ | .token .. | .char _ => true
  | .call nt _ => consuming.contains nt
  | _ => false

theorem nonempty_rules :
    consuming.all (fun nt => (productions {} nt).all fun r => r.rhs.any needsToken) = true := by
  decide +kernel

theorem consumes (d : Derivation {} (productions {}) env body ts rest)
    (required : body.any needsToken = true) : rest.length < ts.length := by
  induction d with
  | done => contradiction
  | chars _ _ ih =>
    have := ih (by simpa [needsToken] using required)
    simp only [List.length_append]
    omega
  | word _ next _ | token _ next _ _ | char _ next _ =>
    obtain ⟨part,eq⟩ := next.suffix
    rw [List.length_cons,eq,List.length_append]
    omega
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact ih (by simpa [needsToken] using required)
  | take _ ih =>
    have h := (show _ = true from required)
    simp only [List.any_cons, needsToken, Bool.false_or] at h
    exact ih (by simp [h])
  | call rule _ _ _ next ih cont =>
    rcases Bool.or_eq_true_iff.mp (by simpa only [List.any_cons] using required) with h | h
    · have valid := List.all_eq_true.mp nonempty_rules _ (List.contains_iff_mem.mp h)
      have := ih (List.all_eq_true.mp valid _ rule)
      obtain ⟨part,eq⟩ := next.suffix
      rw [eq, List.length_append] at this
      rw [eq]
      omega
    · have := cont h
      rw [List.length_append]
      omega

theorem grouping_length (p : Parse {} .ParenthesizedExpression args ts) :
    3 ≤ ts.length := by
  obtain ⟨r,mem,⟨d⟩⟩ := Checks.ASI.topRule p
  change r ∈ rulesParenthesizedExpression at mem
  simp only [rulesParenthesizedExpression,List.mem_singleton] at mem
  subst r
  cases d with
  | word _ next =>
    cases next with
    | call rule _ sub _ after =>
      have valid := List.all_eq_true.mp nonempty_rules .Expression (by simp [consuming])
      have step := consumes sub (List.all_eq_true.mp valid _ rule)
      cases after with
      | word _ done =>
        simp only [List.length_cons,List.length_append] at step ⊢
        omega

def emptyCover : Parse {} .PrimaryExpression [] [lp,rp] := by
  refine Derivation.call (part := [lp,rp]) (ts := [])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield, .pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lp,rp]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := lp) rfl (.word (t := rp) rfl .done)

theorem grouping_error : Supplemental.Failure {} (root emptyCover) := by
  refine .impossible (r := ⟨0, (root emptyCover).children.head (by decide +kernel),
    .ParenthesizedExpression, [.off .Yield,.off .Await]⟩) rfl ?_
  rintro ⟨p⟩
  have := grouping_length p
  change 3 ≤ 2 at this
  contradiction

def lb : Token := ⟨[123],false,[]⟩
def rb : Token := ⟨[125],false,[]⟩
def thisToken : Token := ⟨[116,104,105,115],false,[]⟩
def plain : Env := bindArgs {} (fun _ => false) []

def nestedTarget : Parse {} .DestructuringAssignmentTarget [] [lb,rb] := by
  iterate 4 refine Derivation.call (part := [lb,rb]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := [])
    (r := ⟨[],[.call .ObjectLiteral [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := lb) rfl (.word (t := rb) rfl .done)

def patternParse : Parse {} .AssignmentPattern (arrowArgs plain) [lb,rb] := by
  iterate 2 refine Derivation.call (part := [lb,rb]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .word (t := lb) rfl (.word (t := rb) rfl .done)

def lhs := (root nestedTarget).children.head (by decide +kernel)

theorem nested_pattern :
    FullyRefines {} (root nestedTarget)
      (.production .DestructuringAssignmentTarget [lb,rb] plain [root patternParse]) := by
  refine ⟨?_,rfl⟩
  exact .assignment (nt := .DestructuringAssignmentTarget) (env := plain) (before := []) (after := []) lhs rfl rfl patternParse .unchanged .nil

def word (text : List CodePoint) := Node.terminal [⟨text,false,[]⟩]
def branch (nt : NT) (children : List Node := []) :=
  Node.production nt (children.flatMap Node.span) plain children

theorem target_restrictions :
    let rhs := branch .AssignmentExpression
    let stmt := branch .Statement
    isDestructuring lhs = true ∧
    fullyRefined (root nestedTarget) = false ∧
    Supplemental.assignmentContext .AssignmentExpression [] lhs [word [61],rhs] = true ∧
    Supplemental.assignmentContext .AssignmentExpression [] lhs [word [43,61],rhs] = false ∧
    Supplemental.assignmentContext .ForInOfStatement [word [102,111,114],word [40]]
      lhs [word [105,110],branch .Expression,word [41],stmt] = true ∧
    Supplemental.assignmentContext .ForInOfStatement [word [102,111,114],.terminal [awaitToken],
      word [40]] lhs [word [111,102],rhs,word [41],stmt] = true ∧
    Supplemental.assignmentContext .ForInOfStatement [word [102,111,114],.terminal [awaitToken],
      word [40]] lhs [word [105,110],branch .Expression,word [41],stmt] = false ∧
    isDestructuring (branch .ForDeclaration [branch .LetOrConst,
      branch .ForBinding [branch .BindingPattern]]) = true ∧
    isDestructuring (branch .MemberExpression [branch .PrimaryExpression [
      branch .ParenthesizedExpression [word [40],lhs,word [41]]]]) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def ordinaryCall : Parse {} .CoverCallExpressionAndAsyncArrowHead (arrowArgs plain) [thisToken,lp,rp] := by
  refine Derivation.call (part := [thisToken,lp,rp]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [thisToken]) (ts := [lp,rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := [thisToken]) (ts := [lp,rp]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := thisToken) rfl .done
  · refine Derivation.call (part := [lp,rp]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .word (t := lp) rfl (.word (t := rp) rfl .done)

theorem ordinary_call_compatible :
    let raw := branch .CallExpression [root ordinaryCall]
    FullyRefines {} raw (normalizeEquivalentCovers raw) ∧ runtimeCoversReady raw = true :=
  ⟨⟨.callMember _ rfl (Supplemental.callMemberParse ordinaryCall) .unchanged,rfl⟩,rfl⟩

def asyncHead : Parse {} .AsyncArrowHead [] [asyncToken,lp,rp] := by
  refine Derivation.call (part := [asyncToken,lp,rp]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := asyncToken) rfl (.noLT rfl ?_)) rfl .done
  refine Derivation.call (part := [lp,rp]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := lp) rfl ?_) rfl .done
  refine Derivation.call (part := []) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  refine Derivation.call (part := []) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl .done

def awaitUsingHead : Parse {} .AwaitUsingDeclarationHead [] [awaitToken,usingToken] := by
  refine Derivation.call (part := [awaitToken,usingToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word (t := awaitToken) rfl (.noLT rfl (.word (t := usingToken) rfl .done))

theorem async_refinement (cover : Node) (kind : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
    (valid : validAsyncCover cover) (span : cover.span = [asyncToken,lp,rp]) (arrow body : Node) (ts : Stream) :
    Refines {} (.production .AsyncArrowFunction ts plain [cover,arrow,body])
      (.production .AsyncArrowFunction ts plain [root asyncHead,arrow,body]) := by
  cases cover <;> simp [Node.span,Node.symbol] at span kind
  subst_vars
  rename_i env sub
  exact .asyncArrow (.production .CoverCallExpressionAndAsyncArrowHead
    [asyncToken,lp,rp] env sub) rfl valid asyncHead .unchanged .unchanged

theorem await_using_refinement (env : Env) (sub : List Node)
    (bindings semicolon : Node) (ts : Stream) :
    let cover := Node.production .CoverAwaitExpressionAndAwaitUsingDeclarationHead
      [awaitToken,usingToken] env sub
    Refines {} (.production .AwaitUsingDeclaration ts plain [cover,bindings,semicolon])
      (.production .AwaitUsingDeclaration ts plain [root awaitUsingHead,bindings,semicolon]) :=
  .awaitUsing (.production .CoverAwaitExpressionAndAwaitUsingDeclarationHead
    [awaitToken,usingToken] env sub) rfl awaitUsingHead .unchanged

def awaitCover : Parse {} .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.off .Yield]
    [awaitToken,thisToken] := by
  refine Derivation.call (part := [awaitToken,thisToken]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := awaitToken) rfl ?_) rfl .done
  iterate 6 refine Derivation.call (part := [thisToken]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .word (t := thisToken) rfl .done

theorem await_compatible :
    let raw := branch .UnaryExpression [root awaitCover]
    FullyRefines {} raw (normalizeEquivalentCovers raw) ∧ runtimeCoversReady raw = true :=
  ⟨⟨.awaitExpression _ rfl (Grammar.Contains.coveredAwaitExpression awaitCover)
    .unchanged,rfl⟩,rfl⟩

def grouped := [lp,thisToken,rp]

def thisRhs (ρ : Env) : Derivation {} (productions {}) ρ
    [.call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]] [thisToken,rp] [rp] := by
  iterate 20 refine Derivation.call (part := [thisToken]) (ts := [rp]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .word (t := thisToken) rfl .done

def groupedView (ρ : Env) : Node :=
  let inner := bindArgs {} ρ [.on .In,.pass .Yield,.pass .Await]
  .production .ParenthesizedExpression grouped ρ [
    .terminal [lp],.production .Expression [thisToken] inner (thisRhs inner).forest,.terminal [rp]]

def grouping : Parse {} .PrimaryExpression [] grouped := by
  refine Derivation.call (part := grouped) (ts := [])
    (r := ⟨[],[.call .CoverParenthesizedExpressionAndArrowParameterList [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := grouped) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := lp) rfl ?_) rfl .done
  refine Derivation.call (part := [thisToken]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip (.word (t := rp) rfl .done))
  exact thisRhs _

def groupedParse : Parse {} .ParenthesizedExpression (arrowArgs plain) grouped := by
  refine Derivation.call (part := grouped) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := lp) rfl ?_) rfl .done
  refine Derivation.call (part := [thisToken]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  exact thisRhs _

theorem grouped_compatible :
    FullyRefines {} (root grouping) (normalizeEquivalentCovers (root grouping)) ∧
    runtimeCoversReady (root emptyCover) = false := by
  refine ⟨⟨?_,rfl⟩,rfl⟩
  have same : bindArgs {} (fun _ => false) (arrowArgs plain) =
      bindArgs {} (bindArgs {} (fun _ => false) []) [.pass .Yield,.pass .Await] := by
    funext x
    cases x <;> rfl
  refine .grouping _ rfl groupedParse ?_
  change Refines {} (groupedView (bindArgs {} (fun _ => false) (arrowArgs plain)))
    (groupedView (bindArgs {} plain [.pass .Yield,.pass .Await]))
  rw [same]
  exact .unchanged

open Checks.ASI Checks.ASI.SourceCheck in
theorem source_refined :
    RefinedText {} .Script [] debuggerToken.text (restoreSpans [false,true] (root script)) := by
  refine .parsed (gs := [(false,false)]) (original := [debuggerToken]) ?_ script
    (.copy (same_line _ _ _ _ _ rfl) (.eof missing rfl)) ⟨.unchanged,rfl⟩
  exact .emit (inserted := false) (marks := [true]) (.inl rfl) (by simp) whole notTrivia (.eof (.inr rfl))

theorem virtual_punctuation :
    let stmt := restoreSpans [false,true] (root Checks.ASI.debuggerStmt)
    stmt.span = [Checks.ASI.debuggerToken] ∧ stmt.children.map Node.span =
      [[Checks.ASI.debuggerToken], [semi]] :=
  ⟨rfl,rfl⟩

end Checks.Refinement
