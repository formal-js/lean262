import Checks.Declarations
import Checks.LoopAudit
import Ecma262.Runtime.IfAudit

namespace Checks.IfAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.IfAudit
open Checks.Declarations (fn yieldTok lp rp lb rb defTokens y semi)
open Checks.ASI (falsity)
open Checks.LoopAudit (falseExpr falseTest empty)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def ifT : Token := {text := [105,102]}
def elseT : Token := {text := [101,108,115,101],lineBefore := true,leading := [10]}

def short : Parse {} .IfStatement [] [ifT,lp,falsity,rp,semi] := by
  refine Derivation.call (part := [ifT,lp,falsity,rp,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word rfl (.word rfl (falseExpr (rest := [rp,semi]) (.word rfl
    (empty (rest := []) (.look rfl .done)))))

def nestedTokens := [ifT,lp,falsity,rp,ifT,lp,falsity,rp,semi,elseT,semi]

/-- The line terminator before else does not detach it from the inner if. -/
def nested : Parse {} .IfStatement [] nestedTokens := by
  refine Derivation.call (part := nestedTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word rfl (.word rfl (falseExpr (rest := [rp,ifT,lp,falsity,rp,semi,elseT,semi])
    (.word rfl ?_)))
  refine Derivation.call (part := [ifT,lp,falsity,rp,semi,elseT,semi]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp)
    ?_ rfl (.look rfl .done)
  prefixRule [ifT,lp,falsity,rp,semi,elseT,semi] leaving []
  exact .word rfl (.word rfl (falseExpr (rest := [rp,semi,elseT,semi])
    (.word rfl (empty (rest := [elseT,semi]) (.word rfl (empty (rest := []) .done))))))

variable (r : Realm) {δ : Dispatch} {h final : Heap} {err : Abrupt}

def withBrowser (b : Bool) := {r with browser := b}

theorem no_else :
    ∃ s, ScriptSyntax.translateBody r {} {} (root short) = .ok (.body s) ∧
      Runs δ h (s.run r) h (.ok (.normal (some .undefined))) :=
  by
    refine ⟨{code := .ifThen (.literal (.boolean false)) .empty},?_,.done⟩
    rw [show r = withBrowser r r.browser from rfl]
    generalize r.browser = webEnabled
    cases webEnabled <;> rfl

theorem dangling :
    ScriptSyntax.translateBody r {} {} (root nested) =
      .ok (.body {code := .ifThen (.literal (.boolean false)) (.ifElse (.literal (.boolean false)) .empty .empty)}) := by
  rw [show r = withBrowser r r.browser from rfl]
  generalize r.browser = webEnabled
  cases webEnabled <;> rfl

def web : Config := {annexB := true}

abbrev MatchWeb (nt : NT) (tokens : Stream) :=
  ∀ {ρ args rest out body}, Derivation web (productions web) ρ body rest out →
    Derivation web (productions web) ρ (.call nt args :: body) (tokens ++ rest) out

def falseWeb : MatchWeb .Expression [falsity] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 19 prefixRule [falsity] leaving rest
  refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl .done
  exact .call (part := input falsity.text) (ts := []) (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := falsity.text) (ts := []) rfl .done) rfl .done

def functionArm : MatchWeb .FunctionDeclaration defTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := defTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl next
  refine Derivation.call (part := [yieldTok]) (ts := lp :: rp :: lb :: rb :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word rfl .done) rfl (.word rfl ?_)
  refine Derivation.call (part := []) (ts := rp :: lb :: rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Derivation.call (part := []) (ts := rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def webTokens := [ifT,lp,falsity,rp] ++ defTokens

def webIf : Parse web .Script [] webTokens := by
  refine Derivation.call (part := webTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3 prefixRule webTokens leaving []
  refine Derivation.call (part := webTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  refine Derivation.call (part := webTokens) (ts := []) (r := rule .declaration none)
    ?_ (by simp [rule]) ?_ rfl .done
  · exact permitted _ _ (by exact ⟨rfl,rfl⟩) (by simp)
  · refine .word rfl (.word rfl (falseWeb (rest := rp :: defTokens) (.word rfl ?_)))
    exact functionArm (rest := []) (.look rfl .done)

def path : List Nat := [4,0,0,0,0,0]

theorem web_site :
    Grammar.LegacyFunctions.candidates (root webIf) = .ok [⟨path,y⟩] ∧
    varDeclaredNames (root webIf) = .ok [] := ⟨rfl,rfl⟩

theorem web_skipped :
    ∃ program, ScriptSyntax.scriptBody r {} webIf = .ok program ∧
      program.legacySites = [⟨path,y⟩] ∧
      program.variables = [] ∧ Runs δ h (program.run r) h (.ok (.normal (some .undefined))) := by
  refine ⟨_,rfl,rfl,rfl,?_⟩
  exact .done

theorem strict_rejects :
    ScriptSyntax.translateBody r {web with strict := true} {} (root webIf) = .error .syntaxError := by rfl

def bothTokens := webTokens ++ [elseT] ++ defTokens

def both : Parse web .Script [] bothTokens := by
  refine Derivation.call (part := bothTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3 prefixRule bothTokens leaving []
  refine Derivation.call (part := bothTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  refine Derivation.call (part := bothTokens) (ts := []) (r := rule .declaration (some .declaration))
    ?_ (by simp [rule]) ?_ rfl .done
  · exact permitted _ _ ⟨rfl,rfl⟩ (by intro k eq; cases eq; exact ⟨rfl,rfl⟩)
  · refine .word rfl (.word rfl (falseWeb (rest := rp :: (defTokens ++ elseT :: defTokens))
      (.word rfl ?_)))
    exact functionArm (rest := elseT :: defTokens) (.word rfl (functionArm (rest := []) .done))

def otherPath : List Nat := [6,0,0,0,0,0]

open ReferenceRecords

/-- Sources with repeated names retain two activation sites. The false
test enters only the second synthetic block, at child index six. -/
theorem two_functions :
    ∃ program make, ScriptSyntax.scriptBody r {} both = .ok program ∧
      program.legacySites = [⟨path,y⟩,⟨otherPath,y⟩] ∧
      program.variables = [] ∧
      run δ (program.run r) = followed (synthetic δ r otherPath y make)
        (fun c => success (c.updateEmpty .undefined)) := by
  have effect (yes : Statement) (make : IR.FunctionDecl) :
      let no := Ecma262.Runtime.IfAudit.singleton
        {code := .legacyFunction otherPath y, variables := [.function y make]}
      run δ (sequence [ifStatement r falseTest yes (no.run r)]) =
        followed (synthetic δ r otherPath y make.instantiate)
          (fun c => success (c.updateEmpty .undefined)) := by
    intro no
    rw [one_statement,←run_synthetic]
    change run δ (Program.bind (no.run r) fun c => .done (c.updateEmpty .undefined)) = _
    simp only [run_bind,run_done]
    rfl
  exact ⟨_,_,rfl,rfl,rfl,effect _ _⟩

theorem finished_false {name : JSString} :
    Runs δ h (ifStatement r falseTest (.raise .syntaxError) (breakStatement (some name))) h
      (.ok (.breakLoop (some .undefined) (some name))) := .done

theorem abrupt_test {yes no : Statement} {expr : Evaluation}
    (failed : Runs δ h expr final (.error err)) :
    Runs δ h (ifStatement r expr yes no) final (.error err) :=
  (evaluation_iff (no := some no)).mpr (.inl ⟨_,failed,rfl⟩)

theorem abrupt_lookup {yes no : Statement} {expr : Evaluation} {ref : Operand} {mid : Heap}
    (tested : Runs δ h expr mid (.ok ref))
    (failed : Runs δ mid (getValue r ref) final (.error err)) :
    Runs δ h (ifStatement r expr yes no) final (.error err) :=
  (evaluation_iff (no := some no)).mpr (.inr ⟨_,_,tested,.inl ⟨_,failed,rfl⟩⟩)

end Checks.IfAudit
