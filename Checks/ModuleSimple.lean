import Ecma262.Runtime.ModuleCoverage.Simple
import Checks.ModuleExpressionSupport

namespace Checks.ModuleSimple
open Ecma262 Grammar Runtime Grammar.ASI Chart SourceCode
open Checks.ModuleSyntax (cfg)
open Checks.ModuleExpressionSupport (selfToken finalToken letter snoc selfName ScannedAt spaceBefore)
open Runtime.ModuleCoverage

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def debugToken : Token := ⟨[100,101,98,117,103,103,101,114],false,[]⟩
def bareThis : Token := {selfToken with leading := []}
def throwToken : Token := ⟨[116,104,114,111,119],false,[]⟩
def tokens := [semi,debugToken,finalToken,bareThis,finalToken,throwToken,selfToken,finalToken]
def source := rawTokens tokens

private def debugName : ModuleExpressionSupport.Name debugToken.text :=
  snoc (snoc (snoc (snoc (snoc (snoc (snoc (letter 100 rfl)
    101 rfl) 98 rfl) 117 rfl) 103 rfl) 103 rfl) 101 rfl) 114 rfl

private def throwName : ModuleExpressionSupport.Name throwToken.text :=
  snoc (snoc (snoc (snoc (letter 116 rfl) 104 rfl) 114 rfl) 111 rfl) 119 rfl

private theorem semicolon {initial : Bool} {before ts : Grammar.Stream} {pending rest : Source}
    (after : ScannedAt (before ++ [⟨[59],containsLT pending,pending⟩]) false rest ts) :
    ∃ gs, Lexed cfg .Module [] before initial pending gs (59::rest)
      (⟨[59],containsLT pending,pending⟩::ts) (false :: List.replicate ts.length false) := by
  obtain ⟨r,t,ctx⟩ := StableGoal.context cfg .Module [] before initial
  have sem := BlockText.longest (p := 59) cfg rest initial r (.inl rfl) (by intro; decide)
  have step := StableGoal.longest (first := initial) (r := r) (t := false) rfl sem r t
  obtain ⟨_,scan⟩ := after
  exact ⟨_,.emit (inserted := false) ctx (by intro; contradiction) step
    (BlockText.notTrivia (.inl rfl)) scan⟩

def thrown := throwToken.text ++ (32 :: (selfToken.text ++ [32,59]))
def exprAndThrow := bareThis.text ++ (32 :: 59 :: thrown)

theorem scan : ScannedAt [] true source tokens := by
  refine semicolon (rest := debugToken.text ++ (32 :: 59 :: exprAndThrow)) (pending := []) ?_
  refine ModuleExpressionSupport.next (pending := []) (rest := 59 :: exprAndThrow)
    (p := 100) (ps := [101,98,117,103,103,101,114]) debugName rfl ?_
  refine spaceBefore (rest := 59 :: exprAndThrow) ?_
  refine semicolon (rest := exprAndThrow) ?_
  refine ModuleExpressionSupport.next (pending := []) (rest := 59 :: thrown)
    (p := 116) (ps := [104,105,115]) selfName rfl ?_
  refine spaceBefore (rest := 59 :: thrown) ?_
  refine semicolon (rest := thrown) ?_
  refine ModuleExpressionSupport.next (pending := []) (rest := selfToken.text ++ [32,59])
    (p := 116) (ps := [104,114,111,119]) throwName rfl ?_
  refine spaceBefore (rest := selfToken.text ++ [32,59]) ?_
  refine ModuleExpressionSupport.next (rest := [59]) (p := 116) (ps := [104,105,115]) selfName rfl ?_
  refine spaceBefore (rest := [59]) ?_
  refine semicolon (rest := []) ?_
  exact ⟨[],.eof (.inl rfl)⟩

abbrev At (k : NT) (ts : Grammar.Stream) :=
  ∀ (env : Env) (args : List Argument) (rest : Grammar.Stream),
    Derivation cfg (productions cfg) env [.call k args] (ts ++ rest) rest

abbrev Item (k : NT) (ts : Grammar.Stream) :=
  ∀ (env : Env) (rest : Grammar.Stream),
    Derivation cfg (productions cfg) env [.call k []] (ts ++ rest) rest

def asItem {k : NT} {args : List Argument} {ts : Grammar.Stream}
    (member : ⟨[],[.call k args],.always⟩ ∈ productions cfg .Statement) (body : At k ts) :
    Item .ModuleItem ts := by
  intro env rest
  refine Derivation.call (part := ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := ts) (ts := rest) member (by simp) (body _ _ _) rfl .done

def emptyItem : Item .ModuleItem [semi] :=
  asItem (.tail _ (.tail _ (.head _))) (by
    intro env args rest
    exact Derivation.call (part := [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl .done) rfl .done)

def debugItem : Item .ModuleItem [debugToken,finalToken] :=
  asItem (k := .DebuggerStatement) (args := []) (by
    iterate 13 refine .tail _ ?_
    exact .head _) (by
    intro env args rest
    exact Derivation.call (part := [debugToken,finalToken]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done)

def expression {tok : Token} (h : tok.text.map Fin.val = [116,104,105,115])
    (env : Env) (args : List Argument) (rest : Grammar.Stream) :
    Derivation cfg (productions cfg) env [.call .Expression args,.word [59]]
      (tok :: finalToken :: rest) rest := by
  refine Derivation.call (part := [tok]) (ts := finalToken :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20
    refine Derivation.call (part := [tok]) (ts := finalToken :: rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .word (t := tok) h .done

def exprItem : Item .ModuleItem [bareThis,finalToken] :=
  asItem (.tail _ (.tail _ (.tail _ (.head _)))) (by
    intro env args rest
    exact Derivation.call (part := [bareThis,finalToken]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.look rfl (expression (tok := bareThis) rfl _ _ rest)) rfl .done)

def throwItem : Item .ModuleItem [throwToken,selfToken,finalToken] :=
  asItem (k := .ThrowStatement) (args := [.pass .Yield,.pass .Await]) (by
    iterate 11 refine .tail _ ?_
    exact .head _) (by
    intro env args rest
    exact Derivation.call (part := [throwToken,selfToken,finalToken]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl (.noLT rfl (expression (tok := selfToken) rfl _ _ rest))) rfl .done)

def start {ts : Grammar.Stream} (item : Item .ModuleItem ts) : Item .ModuleItemList ts :=
  fun _ rest => .call (part := ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (item _ _) rfl .done

def appendOne (prior : Derivation cfg (productions cfg) env [.call .ModuleItemList []] ts mid)
    (last : Derivation cfg (productions cfg) env [.call .ModuleItem []] mid rest) :
    Derivation cfg (productions cfg) env [.call .ModuleItemList [],.call .ModuleItem []] ts rest := by
  cases prior with
  | call m en sub check next => cases next; exact .call m en sub check last

def more {ts us : Grammar.Stream} (xs : Item .ModuleItemList ts) (item : Item .ModuleItem us) :
    Item .ModuleItemList (ts ++ us) := by
  intro env rest
  refine Derivation.call (part := ts ++ us) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  rw [List.append_assoc]
  exact appendOne (xs _ (us ++ rest)) (item _ _)

def parsed : Parse cfg .Module [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact more (more (more (start emptyItem) debugItem) exprItem) throwItem _ []

theorem text : RefinedText cfg .Module [] source (root parsed) := by
  obtain ⟨_,scanOK⟩ := scan
  refine .parsed scanOK parsed ?_ (⟨.unchanged,rfl⟩ : FullyRefines _ (root parsed) (root parsed))
  iterate 8
    refine .copy (fun h => Bool.false_ne_true h.1) ?_
  exact .finish

theorem accepted : Accepted .module {} source (root parsed) := by
  refine ⟨text,rfl,rfl,SourceSuccess.pattern_coverage ?_⟩
  intro lit h
  change lit ∈ ([] : List Node) at h
  cases h

theorem ordinary : ∀ x ∈ ModuleBody.items (root parsed), Simple.supported x = true := by
  iterate 4 (refine List.forall_mem_cons.mpr ⟨rfl,?_⟩)
  exact fun _ m => List.not_mem_nil m |>.elim

theorem all_four (r : Realm) :
    let realm := {r with browser := false}
    localSupport realm {} (root parsed) ∧
      ModuleBody.compile realm (root parsed) = .ok
        (ExportAudit.assembleCode realm {} [
          StatementAudit.plain .empty,
          StatementAudit.plain .debugger,
          StatementAudit.plain (.expression .this),
          StatementAudit.plain (.throw .this)]) := by
  intro realm
  refine ⟨Simple.every (r := realm) (opts := {}) accepted ?_,rfl⟩
  exact fun _ m => Bool.or_eq_true_iff.mpr (.inl (ordinary _ m))

def nextLine : Token := {selfToken with leading := [10],lineBefore := true}

theorem no_line_after_throw :
    ¬Nonempty (Parse cfg .ThrowStatement [.off .Yield,.on .Await] [throwToken,nextLine,finalToken]) := by
  rintro ⟨parse⟩
  generalize h : [throwToken,nextLine,finalToken] = stream at parse
  cases parse with
  | call m _ body _ done =>
    cases done
    change _ ∈ rulesThrowStatement at m
    cases List.mem_singleton.mp m
    rw [← h] at body
    cases body with
    | word _ rest => cases rest with
      | noLT bad _ => contradiction

end Checks.ModuleSimple
