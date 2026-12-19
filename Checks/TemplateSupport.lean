import Ecma262.Runtime.ExpressionCoverage.Template
import Ecma262.Runtime.TemplateAudit.Untagged
import Ecma262.Runtime.SourceDecision
import Checks.AtomSupport
import Checks.PatternAudit

namespace Checks.TemplateSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Checks.AtomSupport (context valid)
open Checks.ClassSyntax (MatchNT)
open Checks.PatternAudit (thisT thisRhs rhs)
open LoopAudit

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def head : Token := {text := [96,36,123]}
def middle : Token := {text := [125,36,123]}
def last : Token := {text := [125,96]}
def single : Token := {text := [96,96]}

def thisExpression : MatchNT .Expression [thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact thisRhs (rest := rest) .done

def empty (args : List Argument) : Parse {} .TemplateLiteral args [single] := by
  refine Derivation.call (part := [single]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := single) ?_ .done) rfl .done
  exact .call (part := input single.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [96]) (ts := input [96]) rfl
      (.skip (.chars (ps := [96]) (ts := []) rfl .done))) rfl .done

def tokens := [head,thisT,middle,thisT,middle,thisT,last]

/-- The three identical expressions exercise the head, the singleton
middle and the left-recursive middle alternative. -/
def triple (args : List Argument) : Parse {} .TemplateLiteral args tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := head) ?_ ?_) rfl .done
  · exact .call (part := input head.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [96]) (ts := input [36,123]) rfl
        (.skip (.chars (ps := [36,123]) (ts := []) rfl .done))) rfl .done
  refine thisExpression (rest := [middle,thisT,middle,thisT,last]) ?_
  refine Derivation.call (part := [middle,thisT,middle,thisT,last]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [middle,thisT,middle,thisT]) (ts := [last]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.token (t := last) ?_ .done)
  · refine Derivation.call (part := [middle,thisT]) (ts := [middle,thisT,last]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.token (t := middle) ?_ (thisExpression (rest := [middle,thisT,last]) .done))
      rfl (.token (t := middle) ?_ (thisExpression (rest := [last]) .done))
    all_goals
      exact .call (part := input middle.text) (ts := []) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.chars (ps := [125]) (ts := input [36,123]) rfl
          (.skip (.chars (ps := [36,123]) (ts := []) rfl .done))) rfl .done
  · exact .call (part := input last.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [125]) (ts := input [96]) rfl
        (.skip (.chars (ps := [96]) (ts := []) rfl .done))) rfl .done

theorem inputParsed {ctx : Context} {args : List Argument} {ts : Grammar.Stream}
    (p : Parse ctx.grammar .TemplateLiteral args ts) (ok : Valid ctx (ASI.restoreSpans [] (root p))) :
    Input ctx .TemplateLiteral (ASI.restoreSpans [] (root p)) := by
  refine ⟨?_,ok⟩
  cases p with
  | call r on d checked finish =>
    cases finish
    simp only [root,List.append_nil]
    exact .make ⟨_,r,on,checked,d,rfl⟩ .unchanged []

def exampleTree (args : List Argument) := ASI.restoreSpans [] (root (triple args))
def emptyTree (args : List Argument) := ASI.restoreSpans [] (root (empty args))

theorem no_substitutions (r : Realm) (strict : Bool) :
    Typed (context r strict) (emptyTree []) ∧ TemplateReady (context r strict) (emptyTree [.on .Tagged]) := by
  constructor
  · have p := inputParsed (ctx := context r strict) (empty []) (valid rfl (by cases strict <;> rfl))
    exact Templates.untagged p rfl (Templates.children_of_list (fun _ mem => nomatch mem))
  · have p := inputParsed (ctx := context r strict) (empty [.on .Tagged]) (valid rfl (by cases strict <;> rfl))
    exact Templates.tagged p rfl (Templates.children_of_list (fun _ mem => nomatch mem))

theorem triple_substitutions (r : Realm) (strict : Bool) :
    Typed (context r strict) (exampleTree []) ∧
    TemplateReady (context r strict) (exampleTree [.on .Tagged]) := by
  constructor
  · intro path tail
    exact ⟨Templates.value (exampleTree []) [rhs.code,rhs.code,rhs.code],
      by cases tail <;> rfl,rfl,rfl,rfl⟩
  · intro path
    exact ⟨[rhs.code,rhs.code,rhs.code],rfl⟩

theorem repeated_tag_paths (r : Realm) (path : List Nat) :
    let n := exampleTree [.on .Tagged]
    let subs := [rhs.code,rhs.code,rhs.code]
    compile r {} n path {} false = .ok (.template path n subs) ∧
    (templateExpressions n).length = 3 ∧ (templateTokens n).length = 4 ∧
    [ [0,1], [0,2,0,0,1], [0,2,0,2] ].map (AnnexC.occurrence n) =
      (templateExpressions n).map some := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- For every accepted untagged site with substitutions, obtain the
middle-list decomposition and sequential evaluation from compilation.
No supplementary width or path hypothesis is used. -/
theorem sequential {ctx : Context} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (p : Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs))
    (tag : ρ .Tagged = false)
    (children : Templates.Children ctx (.production .TemplateLiteral ts ρ xs))
    (nonempty : templateExpressions (.production .TemplateLiteral ts ρ xs) ≠ [])
    (δ : Dispatch) (path : List Nat) (tail : Bool) :
    let n := Node.production .TemplateLiteral ts ρ xs
    ∃ e firstToken firstValue, ∃ pairs : List (Node × IR.Exp), ∃ finalToken,
      compile ctx.realm ctx.opts n path ctx.cfg tail = .ok (.expr e) ∧
      templateTokens n = firstToken :: (pairs.map Prod.fst ++ [finalToken]) ∧
      Templates.Certificate ctx n path (firstValue :: pairs.map Prod.snd) ∧
      ReferenceRecords.run δ (e.eval ctx.realm) =
        TemplateAudit.evaluateSubstitutions δ ctx.realm firstToken (firstValue.denote ctx.realm)
          (pairs.map fun q => (q.1,q.2.denote ctx.realm)) finalToken := by
  obtain ⟨subs,done,cert⟩ := Templates.support p children path tail
  simp only [Templates.output,tag,Bool.false_eq_true,ite_false] at done
  rcases cert.split with ⟨_,_,rfl⟩|⟨firstToken,firstValue,pairs,finalToken,tokensEq,rfl⟩
  · exact False.elim (nonempty (List.length_eq_zero_iff.mp cert.ordered.length))
  · refine ⟨_,firstToken,firstValue,pairs,finalToken,done,tokensEq,cert,?_⟩
    have shape : (firstValue :: pairs.map Prod.snd).map (·.denote ctx.realm) =
        firstValue.denote ctx.realm :: (pairs.map fun q => (q.1,q.2.denote ctx.realm)).map Prod.snd := by
      simp [List.map_map,Function.comp_def]
    have tokens : templateTokens (Node.production .TemplateLiteral ts ρ xs) = firstToken ::
        ((pairs.map fun q => (q.1,q.2.denote ctx.realm)).map Prod.fst ++ [finalToken]) := by
      simpa [List.map_map,Function.comp_def] using tokensEq
    change ReferenceRecords.run δ (LiteralBounds.templateEvaluation ctx.realm _
      (IR.Code.denoteAll ctx.realm (firstValue :: pairs.map Prod.snd))) = _
    rw [IR.Code.denoteAll_eq,shape]
    exact TemplateAudit.untagged _ _ tokens

def accepted (s : String) : Bool :=
  let src : Grammar.Source := s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩
  match SourceDecision.totalAccepted .script {} src with
  | .yes _ _ => true
  | .no _ => false

#guard accepted "tag`a${`b${this}`}${this}c`;"
#guard accepted "tag`\\x${this}\\u`;"
#guard !accepted "`\\x${this}\\u`;"
#guard !accepted "tag?.`x`;"

end Checks.TemplateSupport
