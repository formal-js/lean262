import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Arrow
import Checks.ModuleArrow

namespace Checks.ArrowParameters
open Ecma262 Grammar Runtime Grammar.ASI Chart SourceCode
open Runtime.ExpressionCoverage
open Checks.ModuleSyntax (cfg)
open Checks.ModuleArrow (arrow addr realm)
open Checks.ModuleArrow.Async (start asyncName)
open Checks.ModuleExpressionSupport (selfToken finalToken selfName letter excluded ScannedAt spaceBefore)

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

def mark (p : CodePoint) : Token := ⟨[p],false,[32]⟩
def array := [mark 91,mark 120,mark 93]
def formal := array ++ [mark 61,selfToken]
def headSpan := start :: mark 40 :: (formal ++ [mark 41])
def operand := headSpan ++ [arrow,selfToken]
def tokens := operand ++ [finalToken]
def source := rawTokens tokens

private theorem recognize {p : CodePoint} (row : ⟨[],[.chars [p.val]],.always⟩ ∈ rulesOtherPunctuator) (g : Goal) (rest : Source) :
    lexical cfg g.nt (p::rest) rest := by
  have common : ⟨[],[.call .CommonToken []],.always⟩ ∈ productions cfg g.nt := by
    cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  refine ⟨Derivation.call (part := input [p]) (ts := input rest) common (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [p]) (ts := input rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [p]) (ts := input rest)
    (r := ⟨[],[.chars [p.val]],.always⟩) row (by simp) (.chars (ps := [p]) (ts := input rest) rfl .done) rfl .done

private theorem mark_step {p : CodePoint} (closed : ParseFailure.Closed cfg excluded p)
    (row : ⟨[],[.chars [p.val]],.always⟩ ∈ rulesOtherPunctuator) (rest : Source) (g : Goal) :
    Longest cfg g (p::32::rest) [p] (32::rest) ∧
      ¬trivia cfg (p::32::rest) (32::rest) := by
  let src : Source := p::32::rest
  have keep (suffix : Source) : ¬trivia cfg src suffix := by
    rintro (hit|hit|hit|hit|hit)
    all_goals exact ParseFailure.Closed.noLexical closed (by decide) hit
  have number (suffix : Source) : ¬lexical cfg .NumericLiteral src suffix :=
    ParseFailure.Closed.noLexical closed (by decide)
  have recognized := recognize row g (32::rest)
  let rows : LexicalRows cfg g.nt src := LexicalTotal.rows cfg (lexicalQuery cfg g.nt src)
  have nonempty : rows.val ≠ [] := by
    obtain ⟨_,m,_⟩ := (rows.endpoint _).mp recognized
    exact List.ne_nil_of_mem m
  let best := LexicalRows.maximum (g := g) rows nonempty
  have max := best.maximal _ recognized
  have parts : p::32::rest = best.chunk ++ best.rest := best.parts
  have lengths := congrArg List.length parts
  simp only [List.length_append,List.length_cons] at max lengths
  have positive : best.chunk ≠ [] := List.ne_nil_of_length_pos (by omega)
  have step : Longest cfg g src best.chunk best.rest :=
    ⟨parts,positive,best.recognized,best.maximal,fun h => False.elim (number _ h)⟩
  refine ⟨⟨rfl,by simp,recognized,?_,fun h => False.elim (number _ h)⟩,keep _⟩
  intro other hit
  have bound := best.maximal _ hit
  by_cases larger : 1 < best.chunk.length
  · have pos : best.chunk[1]? = some 32 := by
      rw [← List.getElem?_append_left (l₂ := best.rest) larger,← parts]
      rfl
    have space : FormatControls.White 32 := (FormatControls.white_iff _).mpr (by decide)
    have lit := FormatControls.white_inside space step (keep _) (List.mem_of_getElem? pos)
    rcases lit with h|h|h|h
    all_goals exact False.elim (ParseFailure.Closed.noLexical closed (by decide) h)
  · simp only [List.length_cons]
    omega

private theorem readMark {p : CodePoint} (closed : ParseFailure.Closed cfg excluded p)
    (row : ⟨[],[.chars [p.val]],.always⟩ ∈ rulesOtherPunctuator)
    {before ts : Grammar.Stream} {rest : Source}
    (after : ScannedAt (before ++ [mark p]) false (32::rest) ts) :
    ScannedAt before false (32::p::32::rest) (mark p::ts) := by
  refine spaceBefore (rest := p::32::rest) ?_
  obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] before false
  obtain ⟨step,keep⟩ := mark_step closed row rest (chooseGoal false r t)
  obtain ⟨_,scan⟩ := after
  exact ⟨_,.emit (inserted := false) ctx (by intro; contradiction) step keep scan⟩

/-- The source `async ( [ x ] = this ) => this ;` includes two different
tokens starting with the same equals sign. -/
theorem scan : ScannedAt [] true source tokens := by
  let tail : Source := 61::62::32::(selfToken.text ++ [32,59])
  let value := selfToken.text ++ (32::41::32::tail)
  refine ModuleExpressionSupport.next (p := 97) (ps := [115,121,110,99]) (pending := [])
    (rest := 40::32::91::32::120::32::93::32::61::32::value) asyncName rfl ?_
  refine readMark (p := 40) (rest := 91::32::120::32::93::32::61::32::value)
    rfl (List.getElem_mem (l := rulesOtherPunctuator) (n := 1) (by decide)) ?_
  refine readMark (p := 91) (rest := 120::32::93::32::61::32::value)
    rfl (List.getElem_mem (l := rulesOtherPunctuator) (n := 3) (by decide)) ?_
  refine spaceBefore (rest := 120::32::93::32::61::32::value) ?_
  refine ModuleExpressionSupport.next (p := 120) (ps := []) (rest := 93::32::61::32::value)
    (letter 120 rfl) rfl ?_
  refine readMark (p := 93) (rest := 61::32::value)
    rfl (List.getElem_mem (l := rulesOtherPunctuator) (n := 4) (by decide)) ?_
  refine readMark (p := 61) (rest := value)
    rfl (List.getElem_mem (l := rulesOtherPunctuator) (n := 37) (by decide)) ?_
  refine spaceBefore (rest := value) ?_
  refine ModuleExpressionSupport.next (p := 116) (ps := [104,105,115]) (rest := 41::32::tail)
    selfName rfl ?_
  refine readMark (p := 41) (rest := tail)
    rfl (List.getElem_mem (l := rulesOtherPunctuator) (n := 2) (by decide)) ?_
  exact ModuleArrow.right headSpan

private abbrev MatchNT (k : NT) (span : Grammar.Stream) :=
  ∀ {ρ args rest out body}, Derivation cfg (productions cfg) ρ body rest out →
    Derivation cfg (productions cfg) ρ (.call k args :: body) (span ++ rest) out

private def rhs : MatchNT .AssignmentExpression [selfToken] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [selfToken]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 19
    refine Derivation.call (part := [selfToken]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .word (t := selfToken) rfl .done

private def x : MatchNT .Identifier [mark 120] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [mark 120]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := mark 120) (letter 120 rfl (rest := []) .done) .done) rfl next

private def literal : MatchNT .LeftHandSideExpression array := by
  intro ρ args rest out body next
  refine Derivation.call (part := array) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2
    refine Derivation.call (part := array) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := array) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := array) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := mark 91) rfl ?_) rfl .done
  refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip ?_) rfl (.word (t := mark 93) rfl .done)
  iterate 19
    refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact x (rest := mark 93::rest) .done

private def cover : MatchNT .CoverCallExpressionAndAsyncArrowHead headSpan := by
  intro ρ args rest out body next
  refine Derivation.call (part := headSpan) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  let more := mark 40 :: (formal ++ mark 41::rest)
  refine Derivation.call (part := [start]) (ts := more) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := [start]) (ts := more) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := [start]) (ts := more) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := [start]) (ts := more) (r := ⟨[],_,.exclude ReservedWord⟩)
      (.head _) (by simp) (.token (t := start) (asyncName (rest := []) .done) .done) rfl .done
  · refine Derivation.call (part := mark 40 :: (formal ++ [mark 41])) (ts := rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word (t := mark 40) rfl ?_) rfl .done
    refine Derivation.call (part := formal) (ts := mark 41::rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.skip (.word (t := mark 41) rfl .done))
    refine Derivation.call (part := formal) (ts := mark 41::rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
    exact literal (rest := mark 61::selfToken::mark 41::rest)
      (.word (t := mark 61) rfl (rhs (rest := mark 41::rest) .done))

def parsed : Parse cfg .Module [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 2
    refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.look rfl ?_) rfl .done
  refine Derivation.call (part := operand) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := operand) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := operand) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine cover (rest := [arrow,selfToken,finalToken]) (.noLT rfl (.word (t := arrow) rfl ?_))
  refine Derivation.call (part := [selfToken]) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.look rfl ?_) rfl .done
  refine Derivation.call (part := [selfToken]) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact rhs (rest := [finalToken]) .done

/-- The same `[ x ] = this` substring is now a binding element
with a pattern and an initializer. -/
def asyncHead : Parse cfg .AsyncArrowHead [] headSpan := by
  refine Derivation.call (part := headSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := start) rfl (.noLT rfl ?_)) rfl .done
  refine Derivation.call (part := mark 40 :: (formal ++ [mark 41])) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := mark 40) rfl ?_) rfl .done
  refine Derivation.call (part := formal) (ts := [mark 41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := formal) (ts := [mark 41]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  iterate 2
    refine Derivation.call (part := formal) (ts := [mark 41]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := formal) (ts := [mark 41]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  let rest := [mark 61,selfToken,mark 41]
  refine Derivation.call (part := array) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.take ?_)
  · refine Derivation.call (part := array) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := mark 91) rfl ?_) rfl .done
    refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := mark 93) rfl .done)
    refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.skip ?_) rfl .done
    iterate 2
      refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := [mark 120]) (ts := mark 93::rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.skip .done)
    exact x (rest := mark 93::rest) .done
  · exact Derivation.call (part := [mark 61,selfToken]) (ts := [mark 41]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := mark 61) rfl (rhs (rest := [mark 41]) .done)) rfl .done

def resolved : Node :=
  (root parsed).fold fun n cs =>
    match n with
    | .production .CoverCallExpressionAndAsyncArrowHead .. => root asyncHead
    | .production nt ts env _ => .production nt ts env cs
    | _ => n

theorem resolution : FullyRefines cfg (root parsed) resolved := by
  refine ⟨?_,rfl⟩
  iterate 6 refine .production (.cons ?_ .nil)
  refine .production (.cons ?_ (.cons .unchanged .nil))
  iterate 2 refine .production (.cons ?_ .nil)
  exact .asyncArrow _ rfl rfl asyncHead .unchanged .unchanged

theorem text : RefinedText cfg .Module [] source resolved := by
  obtain ⟨_,ready⟩ := scan
  refine .parsed ready parsed ?_ resolution
  iterate 11
    refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

theorem accepted : Accepted .module {} source resolved := by
  refine ⟨text,rfl,rfl,SourceSuccess.pattern_coverage ?_⟩
  intro lit h
  change lit ∈ ([] : List Node) at h
  cases h

def tree := (AnnexC.occurrence resolved addr).getD resolved
theorem seen : AnnexC.occurrence resolved addr = some tree := by
  have nonempty : (AnnexC.occurrence resolved addr).isSome = true := rfl
  unfold tree
  cases h : AnnexC.occurrence resolved addr <;> simp_all
theorem advances : Arrow.Returns.plain tree = false ∧ ParameterOperands.arrows tree = true :=
  ⟨rfl,rfl⟩

/-- The typed translation uses only the accepted module, the grammar
positions of the arrow and the induction hypothesis for its children. -/
theorem arrow_typed (r : Realm) :
    Typed (ModuleCoverage.Expressions.context (realm r) {}) tree := by
  have ok : Accepted .module (sourceFeatures (realm r) {}) source resolved := accepted
  have p : Input (ModuleCoverage.Expressions.context (realm r) {}) .AsyncArrowFunction tree :=
    ModuleCoverage.Expressions.input ok seen
  exact ParameterOperands.arrow_module p (by decide) ok seen (ModuleParameters.strict_at seen) rfl
    (ParameterOperands.supply text ⟨_,seen⟩ (Checks.ModuleArrow.ordinary_children rfl _) rfl) advances.2

theorem translated (r : Realm) (base : List Nat) :
    ∃ e, ScriptSyntax.translateBody (realm r) (ModuleBody.cfg (realm r)) {} tree base = .ok (.expr e) ∧
      Metadata (ModuleCoverage.Expressions.context (realm r) {}) tree e :=
  ModuleCoverage.Expressions.translated (r := realm r) (opts := {}) accepted seen (arrow_typed r) base

end Checks.ArrowParameters
