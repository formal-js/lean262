import Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks.Execution
import Ecma262.Runtime.ExpressionCoverage.Core
import Checks.BlocksCore
import Checks.ClassAudit
import Checks.ClassSupport
import Checks.AtomSupport

namespace Checks.ClassStaticBlocks
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
open Checks.ClassSyntax (MatchNT left right staticWord semi atPath)
open Checks.BodiesCore (expression thrown pause throwT debuggerT)
open Checks.BlocksCore (single append)
open Checks.ClassAudit (blockTokens)
open Checks.ClassSupport (accepted)
open Checks.PatternAudit (spacedThis rhs)
open Checks.LoopAudit (falseTest)
open Checks.AtomSupport (input_of_parse valid)
open Checks.ASI (falsity)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def blank : Parse {} .ClassStaticBlock [] [staticWord,left,right] := by
  refine Derivation.call (part := [staticWord,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl ?_)) rfl .done
  refine Derivation.call (part := []) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Derivation.call (part := []) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def make {xs : Grammar.Stream} (list : MatchNT .StatementList xs) :
    MatchNT .ClassStaticBlock (blockTokens xs) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := blockTokens xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  refine .word (t := staticWord) rfl (.word (t := left) rfl ?_)
  change Derivation _ _ _ _ ((xs ++ [right]) ++ rest) rest
  rw [List.append_assoc]
  refine Derivation.call (part := xs) (ts := right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule xs leaving (right :: rest)
  exact .take (list (rest := right :: rest) .done)

def tokens := [falsity,semi,semi,throwT,spacedThis,semi,debuggerT,semi]
def parsed : Parse {} .ClassStaticBlock [] (blockTokens tokens) :=
  make (append (append (append (single expression) Checks.LoopAudit.empty) thrown) pause) (rest := []) .done

def mask := [false,false,false,false,false,false,false,false,false,true,false]
def node := ASI.restoreSpans mask (root parsed)
def bodySite := atPath node [2]
def emptyNode := ASI.restoreSpans [] (root blank)
def emptySite := atPath emptyNode [2]
def context (r : Realm) : Context := ⟨r,{}, {}, {strict := true,annexB := r.browser}⟩

theorem children {ctx : Context} {x : Node} (all : x.children.all core = true) : Ready ctx x := by
  intro y loc
  obtain ⟨path,found⟩ := loc.position
  cases path with
  | nil =>
    cases found
    exact (Nat.lt_irrefl _ loc.smaller).elim
  | cons i rest =>
    cases slot : x.children[i]? <;> simp [Runtime.AnnexC.occurrence,slot] at found
    exact core_typed (List.all_eq_true.mp all _ (List.mem_of_getElem? slot))
      ⟨rest,found⟩ (by decide) (by decide)

private theorem append_test {ts : Grammar.Stream} {ρ : Env} {prev last : Node}
    (lhs : statements prev = true) (rhs : item last = true) :
    statements (.production .StatementList ts ρ [prev,last]) = true := by
  rw [statements.eq_2,lhs,rhs]
  rfl

private theorem single_test {ts : Grammar.Stream} {ρ : Env} {last : Node}
    (yes : item last = true) : statements (.production .StatementList ts ρ [last]) = true := by
  rw [statements.eq_1,yes]

theorem supported : simple node = true := by
  change statements (atPath node [0,0,2]) = true
  refine append_test (append_test (append_test (single_test ?_) ?_) ?_) ?_ <;> rfl

theorem generated (r : Realm) : Block (context r) node bodySite := by
  have p := input_of_parse (ctx := context r) parsed mask (valid rfl rfl)
  obtain ⟨code,proof⟩ := block (ctx := context r) (x := node) p supported (children rfl)
  have pos : node.children[2]? = some bodySite := rfl
  have eq := Option.some.inj (proof.site.symm.trans pos)
  subst code
  exact proof

theorem generated_blank (r : Realm) : Block (context r) emptyNode emptySite := by
  have p := input_of_parse (ctx := context r) blank [] (valid rfl rfl)
  obtain ⟨code,proof⟩ := block (ctx := context r) (x := emptyNode) p rfl (children rfl)
  have pos : emptyNode.children[2]? = some emptySite := rfl
  have eq := Option.some.inj (proof.site.symm.trans pos)
  subst code
  exact proof

def program : ScriptBody :=
  .list ([.expression (.literal (.boolean false)),.empty,.throw rhs.code,.debugger].map
    StatementAudit.plain)

theorem compiled (r : Realm) (path : List Nat) : Body (context r) bodySite path program := by
  obtain ⟨_,cert⟩ := (generated r).bodies path
  have expected : Objects.Gives (context r) path bodySite (.body program) := rfl
  rw [← ScriptSyntax.Piece.body.inj (Except.ok.inj (cert.compiled.symm.trans expected))]
  exact cert

theorem immediate (r : Realm) (path : List Nat) (δ : Dispatch) (h : Heap) :
    Classes.StaticBlocks.Evaluation (context r) emptySite path δ h h
      (.ok (.normal (some .undefined))) := by
  obtain ⟨_,cert⟩ := (generated_blank r).bodies path
  have expected : Objects.Gives (context r) path emptySite (.body empty) := rfl
  apply cert.runs.mp
  rw [ScriptSyntax.Piece.body.inj (Except.ok.inj (cert.compiled.symm.trans expected))]
  exact .done

theorem throws_before_debugger (r : Realm) (path : List Nat) {δ : Dispatch} {h f : Heap}
    {v : Value} (eval : Runs δ h (evalValue r (rhs.eval r)) f (.ok v)) :
    Classes.StaticBlocks.Evaluation (context r) bodySite path δ h f (.ok (.throw v)) := by
  apply (compiled r path).runs.mp
  change Runs δ h (sequence [expressionStatement r falseTest,emptyStatement,
    throwStatement r (rhs.eval r),Program.issue .debugAction]) f _
  apply (StatementAudit.exit_iff (res := .ok (.throw v)) trivial).mpr
  refine ⟨[expressionStatement r falseTest,emptyStatement],throwStatement r (rhs.eval r),
    [Program.issue .debugAction],h,some (.boolean false),.ok (.throw v),rfl,
    .cons (w := some (.boolean false)) .done (.cons (w := none) .done .nil),?_,trivial,rfl⟩
  exact Conventions.question_iff.mpr (.inl ⟨f,v,eval,.done⟩)

theorem closure (r : Realm) (path : List Nat) (active : ExecutionContext) (env : EnvId)
    (stack : ContextStack) :
    let slots := Runtime.ClassAudit.synthetic bodySite path {annexB := r.browser} active env stack
    compileFunction r slots {} = .ok ⟨[],program.denote r⟩ := by
  have aligned : ExpressionCoverage.Classes.Fields.closureConfig r (.ofConfig (context r).cfg) =
      (context r).cfg := by
    simp [ExpressionCoverage.Classes.Fields.closureConfig,SourceFlags.ofConfig,context]
  obtain ⟨_,_,_,proof,compiledFn,_⟩ := (generated r).recompile path aligned active env stack
  have eq := ScriptSyntax.Piece.body.inj (Except.ok.inj
    (proof.compiled.symm.trans (compiled r (1::path)).compiled))
  rw [eq] at compiledFn
  exact compiledFn

def jump : Parse {} .ClassStaticBlock [] (blockTokens [Checks.ClassAudit.breakT,semi]) :=
  make (single Checks.ClassAudit.breakStmt) (rest := []) .done

#guard !simple (root jump)
#guard accepted "class C{static{false;;throw this;debugger}}"
#guard accepted "class C{static{}static{;}}"
#guard !accepted "class C{static{return;}}"
#guard !accepted "class C{static{await this;}}"
#guard !accepted "class C{static{break;}}"

end Checks.ClassStaticBlocks
