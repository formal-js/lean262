import Ecma262.Runtime.ExpressionCoverage.Arrow.Module
import Checks.ModuleExpressionSupport

namespace Checks.ModuleArrow
open Ecma262 Grammar Runtime Grammar.ASI Chart SourceCode
open Runtime.ExpressionCoverage
open Checks.ModuleSyntax (cfg)
open Checks.ModuleExpressionSupport (selfToken finalToken selfName letter excluded ScannedAt spaceBefore)

set_option maxRecDepth 12288
set_option maxHeartbeats 3200000

def ident : Token := ⟨[120],false,[]⟩
def arrow : Token := ⟨[61,62],false,[32]⟩
def tokens := [ident,arrow,selfToken,finalToken]
def source := rawTokens tokens

private theorem recognize (g : Goal) (rest : Source) :
    lexical cfg g.nt (61::62::rest) rest := by
  have common : ⟨[],[.call .CommonToken []],.always⟩ ∈ productions cfg g.nt := by
    cases g <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  refine ⟨Derivation.call (part := input [61,62]) (ts := input rest) common (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [61,62]) (ts := input rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [61,62]) (ts := input rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [61,62]) (ts := input rest)
    (r := ⟨[],[.chars [61,62]],.always⟩) (List.getElem_mem (l := rulesOtherPunctuator) (n := 52)
      (by decide)) (by simp) (.chars (ps := [61,62]) (ts := input rest) rfl .done) rfl .done

/-- The arrow wins over '=' for every possible contextual goal.
Extending it beyond '>' would put an ASCII space inside a token that
is neither a comment nor a literal. -/
private theorem arrow_step (rest : Source) (g : Goal) :
    Longest cfg g (61::62::32::rest) [61,62] (32::rest) ∧
      ¬trivia cfg (61::62::32::rest) (32::rest) := by
  let src : Source := 61::62::32::rest
  have closed : ParseFailure.Closed cfg excluded 61 := rfl
  have keep (suffix : Source) : ¬trivia cfg src suffix := by
    rintro (hit|hit|hit|hit|hit)
    all_goals exact ParseFailure.Closed.noLexical closed (by decide) hit
  have number (suffix : Source) : ¬lexical cfg .NumericLiteral src suffix :=
    ParseFailure.Closed.noLexical closed (by decide)
  have recognized := recognize g (32::rest)
  let rows : LexicalRows cfg g.nt src := LexicalTotal.rows cfg (lexicalQuery cfg g.nt src)
  have nonempty : rows.val ≠ [] := by
    obtain ⟨_,m,_⟩ := (rows.endpoint _).mp recognized
    exact List.ne_nil_of_mem m
  let best := LexicalRows.maximum (g := g) rows nonempty
  have max := best.maximal _ recognized
  have parts : 61::62::32::rest = best.chunk ++ best.rest := best.parts
  have lengths := congrArg List.length parts
  simp only [List.length_append,List.length_cons] at max lengths
  have positive : best.chunk ≠ [] := List.ne_nil_of_length_pos (by omega)
  have step : Longest cfg g src best.chunk best.rest :=
    ⟨parts,positive,best.recognized,best.maximal,fun h => False.elim (number _ h)⟩
  refine ⟨⟨rfl,by simp,recognized,?_,fun h => False.elim (number _ h)⟩,keep _⟩
  intro other hit
  have bound := best.maximal _ hit
  by_cases larger : 2 < best.chunk.length
  · have pos : best.chunk[2]? = some 32 := by
      rw [← List.getElem?_append_left (l₂ := best.rest) larger,← parts]
      rfl
    have space : FormatControls.White 32 := (FormatControls.white_iff _).mpr (by decide)
    have lit := FormatControls.white_inside space step (keep _) (List.mem_of_getElem? pos)
    rcases lit with h|h|h|h
    all_goals exact False.elim (ParseFailure.Closed.noLexical closed (by decide) h)
  · simp only [List.length_cons]
    omega

theorem right (before : Grammar.Stream) :
    ScannedAt before false (32::61::62::32::(selfToken.text ++ [32,59])) [arrow,selfToken,finalToken] := by
  refine spaceBefore (rest := 61::62::32::(selfToken.text ++ [32,59])) ?_
  have later : ScannedAt (before ++ [arrow]) false (32::(selfToken.text ++ [32,59])) [selfToken,finalToken] := by
    refine spaceBefore (rest := selfToken.text ++ [32,59]) ?_
    refine ModuleExpressionSupport.next (p := 116) (ps := [104,105,115]) (rest := [59]) selfName rfl ?_
    refine spaceBefore (rest := [59]) ?_
    obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] (before ++ [arrow,selfToken]) false
    have sem := BlockText.longest (p := 59) cfg [] false r (.inl rfl) (by intro; contradiction)
    have step := StableGoal.longest (first := false) (r := r) (t := false) rfl sem r t
    rw [List.append_assoc]
    exact ⟨_,.emit (inserted := false) ctx (by intro; contradiction) step (BlockText.notTrivia (.inl rfl))
      (.eof (.inl rfl))⟩
  obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] before false
  obtain ⟨step,keep⟩ := arrow_step (selfToken.text ++ [32,59]) (chooseGoal false r t)
  obtain ⟨_,done⟩ := later
  exact ⟨_,.emit (inserted := false) ctx (by intro; contradiction) step keep done⟩

theorem scan : ScannedAt [] true source tokens := by
  refine ModuleExpressionSupport.next (p := 120) (ps := []) (pending := [])
    (rest := 61::62::32::(selfToken.text ++ [32,59])) (letter 120 rfl) rfl ?_
  exact right [ident]

def operand := [ident,arrow,selfToken]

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
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := operand) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [ident]) (ts := [arrow,selfToken,finalToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.noLT rfl (.word rfl ?_))
  · refine Derivation.call (part := [ident]) (ts := [arrow,selfToken,finalToken]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := [ident]) (ts := [arrow,selfToken,finalToken])
      (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
      (.token (letter 120 rfl (rest := []) .done) .done) rfl .done
  · refine Derivation.call (part := [selfToken]) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    iterate 21
      refine Derivation.call (part := [selfToken]) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    exact .word (t := selfToken) rfl .done

theorem text : RefinedText cfg .Module [] source (root parsed) := by
  obtain ⟨_,ready⟩ := scan
  refine .parsed ready parsed ?_ (⟨.unchanged,rfl⟩ : FullyRefines _ (root parsed) (root parsed))
  iterate 4
    refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

theorem accepted : Accepted .module {} source (root parsed) := by
  refine ⟨text,rfl,rfl,SourceSuccess.pattern_coverage ?_⟩
  intro lit h
  change lit ∈ ([] : List Node) at h
  cases h

def addr : List Nat := List.replicate 9 0
def tree := (AnnexC.occurrence (root parsed) addr).getD (root parsed)

theorem seen : AnnexC.occurrence (root parsed) addr = some tree := rfl
theorem kind : tree.symbol = some .ArrowFunction := rfl

theorem ordinary_children {tree : Node} (children : tree.children.all core = true)
    (ctx : Context) : Smaller ctx tree := by
  intro y below
  obtain ⟨⟨path,found⟩,small⟩ := below
  cases path with
  | nil =>
    change some tree = some y at found
    cases found
    exact False.elim ((Nat.lt_irrefl _) small)
  | cons idx rest =>
    cases slot : tree.children[idx]? with
    | none => simp [AnnexC.occurrence,slot] at found
    | some child =>
      simp only [AnnexC.occurrence,slot,Bind.bind,Option.bind] at found
      have ordinary := List.all_eq_true.mp children _ (List.mem_of_getElem? slot)
      exact core_solved (core_down ordinary ⟨rest,found⟩) _

def realm (r : Realm) := {r with browser := false}

/-- The accepted module source `x => this ;` supplies the formal
binding's strict checks and its decoded spelling to compilation. -/
theorem arrow_typed (r : Realm) :
    Typed (ModuleCoverage.Expressions.context (realm r) {}) tree := by
  have ok : Accepted .module (sourceFeatures (realm r) {}) source (root parsed) := accepted
  have p : Input (ModuleCoverage.Expressions.context (realm r) {}) .ArrowFunction tree :=
    ModuleCoverage.Expressions.input ok seen
  exact Runtime.ExpressionCoverage.Arrow.typed_module p (by decide) ok seen
    (ModuleParameters.strict_at seen) rfl (ordinary_children rfl _) rfl

theorem translated (r : Realm) (base : List Nat) :
    ∃ e, ScriptSyntax.translateBody (realm r) (ModuleBody.cfg (realm r)) {} tree base = .ok (.expr e) ∧
      Metadata (ModuleCoverage.Expressions.context (realm r) {}) tree e :=
  ModuleCoverage.Expressions.translated (r := realm r) (opts := {}) accepted seen (arrow_typed r) base

namespace Async

def start : Token := ⟨[97,115,121,110,99],false,[]⟩
def binder (bad : Bool) : Token :=
  ⟨if bad then [121,105,101,108,100] else [120],false,[32]⟩
def operand (bad : Bool) := [start,binder bad,arrow,selfToken]
def tokens (bad : Bool) := operand bad ++ [finalToken]
def source (bad : Bool) := rawTokens (tokens bad)

open Checks.ModuleExpressionSupport (Name snoc)

def asyncName : Name start.text :=
  snoc (snoc (snoc (snoc (letter 97 rfl) 115 rfl) 121 rfl) 110 rfl) 99 rfl

def yieldName : Name (binder true).text :=
  snoc (snoc (snoc (snoc (letter 121 rfl) 105 rfl) 101 rfl) 108 rfl) 100 rfl

theorem scan (bad : Bool) : ScannedAt [] true (source bad) (tokens bad) := by
  let suffix : Source := 61::62::32::(selfToken.text ++ [32,59])
  refine ModuleExpressionSupport.next (p := 97) (ps := [115,121,110,99]) (pending := [])
    (rest := (binder bad).text ++ 32::suffix) asyncName rfl ?_
  refine spaceBefore (rest := (binder bad).text ++ 32::suffix) ?_
  cases bad
  · exact ModuleExpressionSupport.next (p := 120) (ps := []) (rest := suffix)
      (letter 120 rfl) rfl (right [start,binder false])
  · exact ModuleExpressionSupport.next (p := 121) (ps := [105,101,108,100]) (rest := suffix)
      yieldName rfl (right [start,binder true])

def parsed (bad : Bool) : Parse cfg .Module [] (tokens bad) := by
  refine Derivation.call (part := tokens bad) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 2
    refine Derivation.call (part := tokens bad) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens bad) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens bad) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens bad) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens bad) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.look (by cases bad <;> rfl) ?_) rfl .done
  refine Derivation.call (part := operand bad) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := operand bad) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  refine Derivation.call (part := operand bad) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := start) rfl (.noLT (by cases bad <;> rfl) ?_)) rfl .done
  refine Derivation.call (part := [binder bad]) (ts := [arrow,selfToken,finalToken])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.noLT rfl (.word rfl ?_))
  · cases bad
    · refine Derivation.call (part := [binder false]) (ts := [arrow,selfToken,finalToken])
        (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
      exact Derivation.call (part := [binder false]) (ts := [arrow,selfToken,finalToken])
        (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
        (.token (letter 120 rfl (rest := []) .done) .done) rfl .done
    · exact Derivation.call (part := [binder true]) (ts := [arrow,selfToken,finalToken])
        (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word rfl .done) rfl .done
  · refine Derivation.call (part := [selfToken]) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl ?_) rfl .done
    iterate 21
      refine Derivation.call (part := [selfToken]) (ts := [finalToken]) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
    exact .word (t := selfToken) rfl .done

theorem text (bad : Bool) : RefinedText cfg .Module [] (source bad) (root (parsed bad)) := by
  have spans : restoreSpans (List.replicate (tokens bad).length false) (root (parsed bad)) =
      root (parsed bad) := by cases bad <;> rfl
  rw [← spans]
  obtain ⟨_,ready⟩ := scan bad
  refine .parsed ready (parsed bad) ?_ (⟨.unchanged,?_⟩ : FullyRefines _ (root (parsed bad)) (root (parsed bad)))
  · cases bad
    all_goals
      iterate 5
        refine .copy (fun h => Bool.false_ne_true h.1) ?_
      exact .finish
  · cases bad <;> rfl

theorem accepted : Accepted .module {} (source false) (root (parsed false)) := by
  refine ⟨text false,rfl,rfl,SourceSuccess.pattern_coverage ?_⟩
  intro lit h
  change lit ∈ ([] : List Node) at h
  cases h

def tree := (AnnexC.occurrence (root (parsed false)) addr).getD (root (parsed false))

theorem seen : AnnexC.occurrence (root (parsed false)) addr = some tree := rfl

theorem arrow_typed (r : Realm) :
    Typed (ModuleCoverage.Expressions.context (realm r) {}) tree := by
  have ok : Accepted .module (sourceFeatures (realm r) {}) (source false) (root (parsed false)) := accepted
  have p : Input (ModuleCoverage.Expressions.context (realm r) {}) .AsyncArrowFunction tree :=
    ModuleCoverage.Expressions.input ok seen
  exact Runtime.ExpressionCoverage.Arrow.typed_module p (by decide) ok seen
    (ModuleParameters.strict_at seen) rfl (ordinary_children rfl _) rfl

/-- `async yield => this ;` matches the grammar and the ASI constraints.
The module's strict mode disallows the parameter name. -/
theorem strict_yield :
    RefinedText cfg .Module [] (source true) (root (parsed true)) ∧
    check .module {} (root (parsed true)) = .error .syntaxError ∧
    ¬ Accepted .module {} (source true) (root (parsed true)) := by
  refine ⟨text true,rfl,fun ok => ?_⟩
  have bad := ok.errors
  have fail : check .module {} (root (parsed true)) = .error .syntaxError := rfl
  rw [fail] at bad
  contradiction

end Async

end Checks.ModuleArrow
