import Checks.LoopAudit
import Ecma262.Runtime.SwitchAudit

namespace Checks.SwitchAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.SwitchAudit
open Checks.ClassSyntax (MatchNT left right)
open Checks.ASI (lp rp falsity)
open Checks.LoopAudit (falseExpr falseTest)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def kw : Token := {text := [115,119,105,116,99,104]}
def caseT : Token := {text := [99,97,115,101]}
def defT : Token := {text := [100,101,102,97,117,108,116]}
def colon : Token := {text := [58]}

def spaced : Token := {falsity with leading := [32]}

def spacedExpr : MatchNT .Expression [spaced] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [spaced]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 19 prefixRule [spaced] leaving rest
  refine Derivation.call (part := [spaced]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [spaced]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl .done
  exact .call (part := input spaced.text) (ts := []) (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := spaced.text) (ts := []) rfl .done) rfl .done

def single : MatchNT .CaseClauses [caseT,spaced,colon] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [caseT,spaced,colon]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [caseT,spaced,colon]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .word rfl (spacedExpr (rest := colon::rest) (.word rfl (.skip .done)))

def middle : MatchNT .DefaultClause [defT,colon] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [defT,colon]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact .word rfl (.word rfl (.skip .done))

def tokens := [kw,lp,falsity,rp,left,caseT,spaced,colon,defT,colon,caseT,spaced,colon,right]

def sample : Parse {} .SwitchStatement [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine .word rfl (.word rfl (falseExpr
    (rest := [rp,left,caseT,spaced,colon,defT,colon,caseT,spaced,colon,right]) (.word rfl ?_)))
  refine Derivation.call (part := [left,caseT,spaced,colon,defT,colon,caseT,spaced,colon,right])
    (ts := []) (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word rfl (.take (single (rest := [defT,colon,caseT,spaced,colon,right])
    (middle (rest := [caseT,spaced,colon,right]) (.take (single (rest := [right]) (.word rfl .done))))))

example : Switch {} (root sample) := switch_parse sample

def blank : ScriptBody := {code := .empty}
def falseCode : IR.Exp := .literal (.boolean false)
def samplePlan : Plan := ⟨[(falseCode,blank)],some (blank,[(falseCode,blank)])⟩

def withBrowser (r : Realm) (b : Bool) := {r with browser := b}

example (r : Realm) : ScriptSyntax.translateBody r {} {} (root sample) =
    .ok (.body (samplePlan.statement falseCode (legacy r {}))) := by
  have replace : r = withBrowser r r.browser := by rfl
  rw [replace]
  generalize r.browser = b
  cases b <;> rfl

def val (v : Value) : Evaluation := .done (.value v)

example (r : Realm) (s : Statement) :
    caseSelected r (.number .zero) ⟨val (.number .negZero),s⟩ = .done true := rfl
example (r : Realm) (s : Statement) :
    caseSelected r (.number .zero) ⟨val (.bigint 0),s⟩ = .done false := rfl
example (r : Realm) (s : Statement) :
    caseSelected r (.number .nan) ⟨val (.number .nan),s⟩ = .done false := rfl

example (r : Realm) (s d : Statement) (later : Evaluation) (n : JSString) (v : Value) :
    caseBlockEvaluation r .null
      ⟨[⟨val .undefined,s⟩], some (d,[⟨val .null,.done (.normal (some v))⟩,
        ⟨later,breakStatement (some n)⟩])⟩ = .done (.breakLoop (some v) (some n)) := rfl

example (r : Realm) (s : Statement) (n : JSString) (v : Value) :
    caseBlockEvaluation r .undefined
      ⟨[⟨val .null,s⟩], some (.done (.normal (some v)),[⟨val .null,emptyStatement⟩,
        ⟨val .null,continueStatement (some n)⟩])⟩ = .done (.continueLoop (some v) (some n)) := rfl

example (r : Realm) (s d : Statement) :
    caseBlockEvaluation r .null
      ⟨[⟨val .undefined,s⟩], some (d,[⟨.raise .rangeError,s⟩])⟩ = .raise .rangeError := rfl

def late (n : JSString) (strict constant : Bool) (s : IR.Stmt) : Plan :=
  ⟨[((Syntax.identifierExpr strict n.val).code,blank)],
    some ({code := s,lexical := [⟨n,constant⟩]},[])⟩

/-- A default-clause binding is in scope in an earlier selector. Even
through labelled execution, the failed read restores the caller's stack. -/
example {δ : Dispatch} {r : Realm} {ctx : ExecutionContext} {stack : ContextStack}
    {h : Heap} {env : EnvId} (n : JSString) (strict constant leg : Bool) (s : IR.Stmt)
    (names : List JSString) (top : h.contexts = ctx :: stack) (vacant : h.envs env = none) :
    ∃ final, Runs δ h ((labels names ((late n strict constant s).statement (.literal .null) leg)).run r)
      final (.error (.fault .referenceError)) ∧ final.contexts = h.contexts := by
  obtain ⟨final,_,ran,same,_⟩ := temporal_dead_zone (δ := δ) (r := r) n strict constant leg
    .null emptyStatement [] (some (s.denote r,[])) top vacant
  refine ⟨final,(labelled_execution _ names).mpr ⟨.error (.fault .referenceError),?_,rfl⟩,same⟩
  change ReferenceRecords.run δ _ _ _ _ at ran
  rw [run_switch] at ran
  exact ran

example (v : Value) (n : JSString) (names : List JSString) :
    LoopAudit.normalize (n::names) (.breakLoop (some v) (some n)) = .normal (some v) ∧
    LoopAudit.normalize (n::names) (.continueLoop (some v) (some n)) =
      .continueLoop (some v) (some n) := by simp [LoopAudit.normalize]

end Checks.SwitchAudit
