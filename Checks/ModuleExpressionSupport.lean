import Ecma262.Runtime.ModuleCoverage.Expressions
import Ecma262.Grammar.Chart.StableGoal
import Ecma262.Grammar.Chart.LexicalTotal
import Ecma262.Grammar.FormatControls.Lexer
import Ecma262.Grammar.BlockText.Marks
import Checks.ModuleCoverage

namespace Checks.ModuleExpressionSupport
open Ecma262 Grammar Runtime Grammar.ASI Chart SourceCode
open Runtime.ModuleCoverage.Expressions hiding input
open Checks.ModuleSyntax (cfg kwExport kwDefault)
open Grammar.FormatControls (White)

set_option maxRecDepth 12288
set_option maxHeartbeats 2500000

/- The source "export default this ;" has an explicit separator
after each word. Establish longest match, without evaluating a parser
or assuming the contextual lexical goals. -/
def excluded : List NT :=
  [.WhiteSpace,.LineTerminator,.LineTerminatorSequence,.Comment,.HashbangComment,
   .MultiLineComment,.SingleLineComment,.SingleLineHTMLOpenComment,
   .SingleLineHTMLCloseComment,.SingleLineDelimitedComment,.HTMLCloseComment,
   .WhiteSpaceSequence,.SingleLineDelimitedCommentSequence,
   .NumericLiteral,.DecimalLiteral,.NonDecimalIntegerLiteral,.DecimalBigIntegerLiteral,
   .LegacyOctalIntegerLiteral,.DecimalIntegerLiteral,.BinaryIntegerLiteral,
   .OctalIntegerLiteral,.HexIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .DecimalDigit,.NonZeroDigit,.StringLiteral,.Template,.NoSubstitutionTemplate,
   .TemplateHead,.RegularExpressionLiteral,.TemplateSubstitutionTail,.TemplateMiddle,.TemplateTail]

abbrev Name (letters : Source) :=
  ∀ {ρ rest out body}, Derivation cfg (productions cfg) ρ body rest out →
    Derivation cfg (productions cfg) ρ (.call .IdentifierName [] :: body) (input letters ++ rest) out

def letter (p : CodePoint) (ok : Class.accepts .idStart p) : Name [p] := by
  intro ρ rest out body next
  refine Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 3
    refine Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .char ok .done

def snoc {ps : Source} (name : Name ps) (p : CodePoint)
    (ok : Class.accepts .idContinue p) : Name (ps ++ [p]) := by
  intro ρ rest out body next
  refine Derivation.call (part := input (ps ++ [p])) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  simp only [input,List.map_append,List.append_assoc]
  refine name (rest := input [p] ++ rest) ?_
  iterate 3
    refine Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .char ok .done

private theorem recognize (g : Goal) {ps : Source} (name : Name ps) (rest : Source) :
    lexical cfg g.nt (ps ++ rest) rest := by
  have alt : ⟨[],[.call .CommonToken []],.always⟩ ∈ productions cfg g.nt := by
    cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  unfold lexical
  rw [show input (ps ++ rest) = input ps ++ input rest by simp [input]]
  refine ⟨Derivation.call (part := input ps) (ts := input rest) alt (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input ps) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact name .done

private theorem word {p : CodePoint} {ps : Source} (name : Name (p :: ps))
    (closed : ParseFailure.Closed cfg excluded p) (rest : Source) (g : Goal) :
    Longest cfg g ((p::ps) ++ 32 :: rest) (p::ps) (32::rest) ∧
      ¬trivia cfg ((p::ps) ++ 32 :: rest) (32::rest) := by
  let src := (p::ps) ++ 32 :: rest
  have keep (suffix : Source) : ¬trivia cfg src suffix := by
    rintro (hit|hit|hit|hit|hit)
    all_goals exact ParseFailure.Closed.noLexical closed (by decide) hit
  have nonnumeric (suffix : Source) : ¬lexical cfg .NumericLiteral src suffix :=
    ParseFailure.Closed.noLexical closed (by decide)
  have recognized := recognize g name (32::rest)
  let rows : LexicalRows cfg g.nt src := LexicalTotal.rows cfg (lexicalQuery cfg g.nt src)
  have nonempty : rows.val ≠ [] := by
    obtain ⟨_,m,_⟩ := (rows.endpoint _).mp recognized
    exact List.ne_nil_of_mem m
  let best := LexicalRows.maximum (g := g) rows nonempty
  have max := best.maximal _ recognized
  have parts : (p::ps) ++ 32 :: rest = best.chunk ++ best.rest := best.parts
  have lengths := congrArg List.length parts
  simp only [List.length_append,List.length_cons] at max lengths
  have positive : best.chunk ≠ [] := List.ne_nil_of_length_pos (by omega)
  have step : Longest cfg g src best.chunk best.rest :=
    ⟨parts,positive,best.recognized,best.maximal,fun h => False.elim (nonnumeric _ h)⟩
  refine ⟨⟨rfl,by simp,recognized,?_,fun h => False.elim (nonnumeric _ h)⟩,keep _⟩
  intro other hit
  have bound := best.maximal _ hit
  by_cases larger : (p::ps).length < best.chunk.length
  · have pos : best.chunk[(p::ps).length]? = some 32 := by
      rw [← List.getElem?_append_left (l₂ := best.rest) larger,← parts,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    have lit := FormatControls.white_inside Ecma262.Grammar.FormatControls.space_white step (keep _) (List.mem_of_getElem? pos)
    rcases lit with h|h|h|h
    all_goals exact False.elim (ParseFailure.Closed.noLexical closed (by decide) h)
  · simp only [List.length_cons] at larger ⊢
    omega

def selfToken : Token := ⟨[116,104,105,115],false,[32]⟩
def finalToken : Token := ⟨[59],false,[32]⟩
def tokens := [kwExport,kwDefault,selfToken,finalToken]
def source := rawTokens tokens

private def exportName : Name kwExport.text :=
  snoc (snoc (snoc (snoc (snoc (letter 101 rfl) 120 rfl) 112 rfl) 111 rfl) 114 rfl) 116 rfl
private def defaultName : Name kwDefault.text :=
  snoc (snoc (snoc (snoc (snoc (snoc (letter 100 rfl) 101 rfl) 102 rfl) 97 rfl)
    117 rfl) 108 rfl) 116 rfl
def selfName : Name selfToken.text :=
  snoc (snoc (snoc (letter 116 rfl) 104 rfl) 105 rfl) 115 rfl

def ScannedAt (before : Grammar.Stream) (initial : Bool) (src : Source)
    (tokens : Grammar.Stream) :=
  ∃ gs, Lexed cfg .Module [] before initial [] gs src tokens (List.replicate tokens.length false)

theorem next {p : CodePoint} {ps pending : Source} (name : Name (p::ps))
    (closed : ParseFailure.Closed cfg excluded p) {before : Grammar.Stream}
    {initial : Bool} {rest : Source} {ts : Grammar.Stream}
    (after : ScannedAt (before ++ [⟨p::ps,containsLT pending,pending⟩]) false (32::rest) ts) :
    ∃ gs, Lexed cfg .Module [] before initial pending gs ((p::ps) ++ 32::rest)
      (⟨p::ps,containsLT pending,pending⟩::ts) (false::List.replicate ts.length false) := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] before initial
  obtain ⟨step,keep⟩ := word name closed rest (chooseGoal initial r t)
  obtain ⟨_,scan⟩ := after
  exact ⟨_,.emit (inserted := false) ctx (by intro; contradiction) step keep scan⟩

theorem spaceBefore {before : Grammar.Stream} {rest : Source} {ts : Grammar.Stream}
    (after : ∃ gs, Lexed cfg .Module [] before false [32] gs rest ts (List.replicate ts.length false)) :
    ScannedAt before false (32::rest) ts := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] before false
  have mark := FormatControls.white_longest cfg (chooseGoal false r t) Ecma262.Grammar.FormatControls.space_white rest (by intro; rfl)
  obtain ⟨_,scan⟩ := after
  exact ⟨_,.discard ctx mark (FormatControls.white_trivia Ecma262.Grammar.FormatControls.space_white mark.recognized) scan⟩

private theorem scan : ScannedAt [] true source tokens := by
  refine next (p := 101) (ps := [120,112,111,114,116]) (pending := [])
    (rest := kwDefault.text ++ 32 :: (selfToken.text ++ [32,59])) exportName rfl ?_
  refine spaceBefore (rest := kwDefault.text ++ 32 :: (selfToken.text ++ [32,59])) ?_
  refine next (p := 100) (ps := [101,102,97,117,108,116])
    (rest := selfToken.text ++ [32,59]) defaultName rfl ?_
  refine spaceBefore (rest := selfToken.text ++ [32,59]) ?_
  refine next (p := 116) (ps := [104,105,115]) (rest := [59]) selfName rfl ?_
  refine spaceBefore (rest := [59]) ?_
  obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] [kwExport,kwDefault,selfToken] false
  have sem := BlockText.longest (p := 59) cfg [] false r (.inl rfl) (by intro; contradiction)
  have step := StableGoal.longest (first := false) (r := r) (t := false) rfl sem r t
  exact ⟨_,.emit (inserted := false) ctx (by intro; contradiction) step (BlockText.notTrivia (.inl rfl))
    (.eof (.inl rfl))⟩

def defaultItem (env : Env) (rest : Grammar.Stream) :
    Derivation cfg (productions cfg) env [.call .ModuleItem []] (tokens ++ rest) rest := by
  refine Derivation.call (part := tokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (by simp) (.word (t := kwExport) rfl (.word (t := kwDefault) rfl (.look rfl ?_))) rfl .done
  refine Derivation.call (part := [selfToken]) (ts := finalToken :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 19
    refine Derivation.call (part := [selfToken]) (ts := finalToken :: rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .word (t := selfToken) rfl .done

def parsed : Parse cfg .Module [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 2
    refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact defaultItem _ []

theorem text : RefinedText cfg .Module [] source (root parsed) := by
  obtain ⟨_,scanOK⟩ := scan
  refine .parsed scanOK parsed ?_ (⟨.unchanged,rfl⟩ : FullyRefines _ (root parsed) (root parsed))
  iterate 4
    refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

theorem accepted : Accepted .module {} source (root parsed) := by
  refine ⟨text,rfl,rfl,SourceSuccess.pattern_coverage ?_⟩
  intro lit h
  change lit ∈ ([] : List Node) at h
  cases h

def decl := (ModuleBody.items (root parsed))[0]'(by decide)
def value := decl.children[2]'(by decide)

theorem shape : ExportAudit.Declaration decl (.defaultExpression value) := .defaultExpression

theorem real_install (r : Realm) (δ : Dispatch) {h : Heap} {id : ModuleId}
    (fresh : h.modules id = none) (host : Option Nat) :
    let realm := {r with browser := false}
    ∃ final, Stored δ realm {} source (root parsed) h final id host
      (defaultCode realm (ExportAudit.defaultSyntax syntheticDefault)
        {code := .this}) := by
  intro realm
  have ok : Accepted .module (sourceFeatures realm {}) source (root parsed) := accepted
  obtain ⟨e,m,final,body,_,stored⟩ := store_default (before := []) (after := []) ok rfl
    (by intro _ mem; cases mem) (by intro _ mem; cases mem) shape rfl fresh δ host
  have rhs : ScriptSyntax.translateBody realm (ModuleBody.cfg realm) {} value [0] =
      .ok (.expr {code := .this}) := rfl
  have stat : moduleSyntax (root parsed) = .ok (ExportAudit.defaultSyntax syntheticDefault) := rfl
  change moduleSyntax (root parsed) = .ok m ∧ _ at stored
  cases rhs.symm.trans body
  cases stat.symm.trans stored.1
  exact ⟨final,stored⟩

open Checks.ModuleCoverage (forwarding reexport)
open Checks.ModuleSyntax (sideEffect sideEffectItem p)

def rows := sideEffect ++ tokens ++ forwarding

def mixed : Parse cfg .Module [] rows := by
  refine Derivation.call (part := rows) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := rows) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := rows) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := sideEffect ++ tokens) (ts := forwarding) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (reexport _)
  exact Derivation.call (part := sideEffect) (ts := tokens ++ forwarding) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (sideEffectItem _ _) rfl (defaultItem _ _)

def summary := (ExportAudit.defaultSyntax syntheticDefault).append Checks.ModuleCoverage.entries

theorem between_headers (r : Realm) :
    Covered (root mixed) ∧ AnnexC.occurrence (root mixed) (itemPath 3 1 ++ [2]) = some value ∧
      check .module (sourceFeatures r {}) (root mixed) = .ok () ∧
      moduleSyntax (root mixed) = .ok summary ∧
      ModuleBody.compile r (root mixed) = .ok (defaultCode r summary
        {code := .this}) := by
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · intro x m
    change List.Mem _ [_,_,_] at m
    cases m with
    | head => rfl
    | tail _ m => cases m with
      | head => rfl
      | tail _ m => cases m with
        | head => rfl
        | tail _ m => cases m
  · obtain ⟨_,doc⟩ := ExportAudit.generated_module mixed
    have pos := (at_node doc (i := 1) (x := decl) rfl).2
    exact ExpressionCoverage.occurrence_append pos (suffix := [2]) (by rfl)
  · rw [← assembled_default (pre := 1) (post := 1)]
    rfl

end Checks.ModuleExpressionSupport
