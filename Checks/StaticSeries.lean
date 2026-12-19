import Ecma262.Runtime.ExpressionCoverage.StaticSeries
import Checks.ClassStaticBlocks

namespace Checks.StaticSeries
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Ecma262.Runtime.ExpressionCoverage.StaticSeries
open Checks.ClassStaticBlocks (context make)
open Checks.BlocksCore (varPattern localConst append single)
open Checks.BodiesCore (thrown pause expression)
open Checks.ClassSyntax (atPath className declarationPath)
open Checks.PatternAudit (rhs)
open Checks.BindingsCore (thisEntry)
open Checks.AtomSupport (valid)

set_option maxRecDepth 20480
set_option maxHeartbeats 3800000

/-- See both declarations in the grammar produced by the Parse derivation.
The first var declaration destructures the iterator's rest into an object
with a default. The following throw prevents the debugger statement. -/
def pattern : Parse {} .ClassStaticBlock []
    (Checks.ClassAudit.blockTokens (Checks.PatternAudit.variableTokens ++
      [Checks.BodiesCore.throwT,Checks.PatternAudit.spacedThis,Checks.ClassSyntax.semi] ++
      [Checks.BodiesCore.debuggerT,Checks.ClassSyntax.semi])) :=
  make (append (append (single varPattern) thrown) pause) (rest := []) .done

def lexical := make (append localConst expression) (ρ := fun _ => false) (args := [])
  (rest := []) .done

def bodySite (node : Node) := (node.children[2]?).getD node

def inner : IR.Pattern :=
  .object true [.mk (.text className) (.mk (.bindingName className) (some rhs.code))] none

def rest : IR.Pattern := .array true [] 1 (some (.binding inner))

def variableCode (_r : Realm) :=
  ScriptSyntax.variables true [([className],.pattern rhs.code rest)]

def patternCode (r : Realm) := ScriptBody.list [variableCode r,
  StatementAudit.plain (.throw rhs.code),StatementAudit.plain .debugger]

def lexicalCode := ScriptBody.list [DeclarationAudit.lexicalBody true .constant [thisEntry],
  StatementAudit.plain (.expression (.literal (.boolean false)))]

private theorem append_test {ts : Grammar.Stream} {ρ : Env} {prev last : Node}
    (lhs : statements prev = true) (rhs : item last = true) :
    statements (.production .StatementList ts ρ [prev,last]) = true := by
  rw [statements.eq_2,lhs,rhs]
  rfl

private theorem single_test {ts : Grammar.Stream} {ρ : Env} {last : Node}
    (yes : item last = true) : statements (.production .StatementList ts ρ [last]) = true := by
  rw [statements.eq_1,yes]

theorem pattern_effect (r : Realm) (path : List Nat) :
    let x := root pattern
    simple x = true ∧ validClassStaticBlockBody (bodySite x) = true ∧
    varDeclaredNames (bodySite x) = .ok [className] ∧
    Objects.Gives (context r) path (bodySite x) (.body (patternCode r)) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change statements (atPath (root pattern) [0,0,2]) = true
  refine append_test (append_test (single_test ?_) ?_) ?_ <;> rfl

theorem lexical_effect (r : Realm) (path : List Nat) :
    let x := root lexical
    simple x = true ∧ validClassStaticBlockBody (bodySite x) = true ∧
    lexicallyDeclaredNames (bodySite x) = .ok [className] ∧
    Objects.Gives (context r) path (bodySite x) (.body (lexicalCode)) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change statements (atPath (root lexical) [0,0,2]) = true
  refine append_test (single_test ?_) ?_ <;> rfl

def source (s : String) : Source :=
  s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

def address := declarationPath.reverse ++ [0]

def check (s : String) : Option Bool := do
  let .yes t _ := SourceDecision.totalAccepted .script {} (source s) | none
  let some x := AnnexC.occurrence t address | none
  let .ok () := forEachWithMode true x (LiteralAudit.expressionCheck false false false) | none
  return simple x && x.children.all core

private theorem smaller {ctx : Context} {x : Node}
    (all : x.children.all core = true) : Smaller ctx x := by
  intro y loc
  obtain ⟨path,found⟩ := loc.position
  cases path with
  | nil =>
    cases found
    exact (Nat.lt_irrefl _ loc.smaller).elim
  | cons i rest =>
    cases slot : x.children[i]? <;> simp [Runtime.AnnexC.occurrence,slot] at found
    exact core_solved (core_down (List.all_eq_true.mp all _ (List.mem_of_getElem? slot))
      ⟨rest,found⟩) ctx

/-- The source tests below select a genuine ClassStaticBlock occurrence
in a complete accepted Script. The result implies a certificate for every
site path, including retranslation by the synthetic function compiler. -/
theorem check_sound (s : String) (r : Realm) (web : r.browser = false)
    (test : check s = some true) :
    ∃ t x code, SourceCode.Accepted .script {} (source s) t ∧
      AnnexC.occurrence t address = some x ∧ Block (context r) x code := by
  unfold check at test
  split at test
  next t ok _ =>
    split at test
    next x found =>
      split at test
      next passed =>
        change some (simple x && x.children.all core) = some true at test
        obtain ⟨yes,all⟩ := Bool.and_eq_true_iff.mp (Option.some.inj test)
        have loc : Within t x := ⟨address,found⟩
        have h := ready (ctx := context r) (CheckedTree.of_accepted ok) loc rfl (smaller all)
        have complete := complete_at ok.parsed.complete found
        have check : forEachWithMode (context r).cfg.strict x
            (LiteralAudit.expressionCheck (context r).cfg.moduleGoal (context r).web false) = .ok () := by
          simp only [context,Context.web,web]; exact passed
        have v : Valid (context r) x := valid complete check
        have gen : StatementAudit.Bindings.Retained (context r).grammar .ClassStaticBlock x := by
          unfold simple at yes
          split at yes
          · exact h.grammar ⟨[],rfl⟩
          · contradiction
        obtain ⟨_,proof⟩ := block (ctx := context r) ⟨gen,v⟩ yes h
        exact ⟨_,_,_,ok,found,proof⟩
      · contradiction
    · contradiction
  · contradiction

#guard check "class C{static{var [,...{C=this}]=this;throw this;debugger;}}" == some true
#guard check "class C{static{const C=this;false;}}" == some true
#guard check "class C{static{let x,y=1;const [z]=this;var v=x,w=0;}}" == some true
#guard check "class C{static{let x=1;var x;}}" == none
#guard check "class C{static{const x;}}" == none
#guard check "class C{static{while(false);}}" == some false

end Checks.StaticSeries
