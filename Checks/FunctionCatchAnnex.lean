import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex
import Ecma262.Runtime.SourceDecision
import Checks.TryAudit

namespace Checks.FunctionCatchAnnex
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open ExpressionCoverage.FunctionLists
open Checks.ClassSyntax (MatchNT binding bindingC left right className varToken semi eqToken)
open Checks.ASI (lp rp)
open Checks.PatternAudit (thisT thisRhs rhs)
open Checks.TryAudit (tryTok catchTok throwTok)
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

def blockTokens := [left,varToken,binding,eqToken,thisT,semi,right]

def declaration : MatchNT .Block blockTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := blockTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl next
  refine Derivation.call (part := [varToken,binding,eqToken,thisT,semi]) (ts := right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [varToken,binding,eqToken,thisT,semi] leaving (right :: rest)
  refine Derivation.call (part := [varToken,binding,eqToken,thisT,semi]) (ts := right :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule [varToken,binding,eqToken,thisT,semi] leaving (right :: rest)
  refine .word rfl ?_
  refine Derivation.call (part := [binding,eqToken,thisT]) (ts := semi :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding,eqToken,thisT] leaving (semi :: right :: rest)
  refine bindingC (rest := eqToken :: thisT :: semi :: right :: rest) (.take ?_)
  prefixRule [eqToken,thisT] leaving (semi :: right :: rest)
  exact .word rfl (thisRhs (rest := semi :: right :: rest) .done)

def nullTok : Token := {text := [110,117,108,108], leading := [32]}
def raising := [left,throwTok,nullTok,semi,right]

def raiseBlock : MatchNT .Block raising := by
  intro ρ args rest out body next
  refine Derivation.call (part := raising) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl next
  refine Derivation.call (part := [throwTok,nullTok,semi]) (ts := right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [throwTok,nullTok,semi] leaving (right :: rest)
  refine Derivation.call (part := [throwTok,nullTok,semi]) (ts := right :: rest)
    (r := ⟨[],[.call .ThrowStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  prefixRule [throwTok,nullTok,semi] leaving (right :: rest)
  refine .word rfl (.noLT rfl ?_)
  refine Derivation.call (part := [nullTok]) (ts := semi :: right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 19 prefixRule [nullTok] leaving (semi :: right :: rest)
  refine Derivation.call (part := [nullTok]) (ts := semi :: right :: rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule [nullTok] leaving (semi :: right :: rest)
  refine .token (t := nullTok) ?_ .done
  firstRule (input nullTok.text)
  exact .chars (ps := nullTok.text) (ts := []) rfl .done

def clause := catchTok :: lp :: binding :: rp :: blockTokens
def tokens := tryTok :: (raising ++ clause)

def parsed : Parse {} .Statement [.on .Return] tokens := by
  refine Derivation.call (part := tokens) (ts := [])
    (r := ⟨[],[.call .TryStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  firstRule tokens
  refine .word rfl (raiseBlock (rest := clause) ?_)
  firstRule clause
  refine .word rfl (.word rfl ?_)
  refine Derivation.call (part := [binding]) (ts := rp :: blockTokens)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (bindingC (rest := rp :: blockTokens) .done)
    rfl (.word rfl (declaration (rest := []) .done))

def program (strict : Bool) :=
  let vars := ScriptSyntax.variables strict
    [([className],.identifier className (some rhs.code))]
  (Runtime.TryAudit.Arms.caught (StatementAudit.Blocks.result false [vars])
    (some (.binding className))).program
      (StatementAudit.Blocks.result false [{code := .throw (.literal .null)}])

/-- The Annex B condition depends on the host and the grammar of the
parameter. The declaration remains in the variable declarations list. -/
theorem modes (realm : Realm) (path : List Nat) (tail strict : Bool) :
    let r := {realm with browser := false}
    let web := {realm with browser := true}
    let t := root parsed
    Flow.Exceptions.test t = false ∧ Flow.Exceptions.Annex.test t = true ∧
    varDeclaredNames t = .ok [className] ∧
    (program strict).variables.flatMap IR.VarDecl.names = [className] ∧
    LoopAudit.compile r {} t path {strict} tail = .error .syntaxError ∧
    LoopAudit.compile r {legacyCatchVar := true} t path {strict} tail =
      .ok (.body (program strict)) ∧
    LoopAudit.compile web {} t path {strict} tail = .ok (.body (program strict)) := by
  cases tail <;> cases strict <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open Flow.Exceptions.Annex EnvironmentRecords

private def thrown (h : Heap) (ctx : ExecutionContext) (stack : ContextStack)
    (a : EnvId) : Heap :=
  {BlockExecution.enter h ctx stack a with contexts := ctx :: stack}

/-- A real parsed and compiled `try { throw null; } catch (C) { var C = this; }`.
Only the fresh catch record receives the initializer. Every old environment
is preserved, including any outer variable binding named C. -/
theorem through_compiler (δ : Dispatch) (r : Realm) (path : List Nat) (tail strict : Bool)
    {h : Heap} {ctx : ExecutionContext} {stack : ContextStack} {g : GlobalEnv} {k a i j : EnvId}
    (top : h.contexts = ctx :: stack) (lex : ctx.lexical = some k)
    (live : h.envs k = some (.global g)) (first : h.envs a = none)
    (free : h.envs i = none) (fresh : h.envs j = none)
    (ia : i ≠ a) (ja : j ≠ a) (ne : i ≠ j) :
    ∃ final,
      Runtime.TryAudit.compiledRun δ {r with browser := true} {} (root parsed) path {strict} tail
        h final (.ok (.normal (some .undefined))) ∧
      final.contexts = h.contexts ∧ (∀ p e, h.envs p = some e → final.envs p = some e) ∧
      ∃ d, final.envs i = some (.declarative d) ∧ d.isCatch = true ∧ d.outer = ctx.lexical ∧
        d.bindings className = some ⟨.mutableBinding false,some g.getThis⟩ := by
  let web := {r with browser := true}
  let mid := thrown h ctx stack a
  have same (p : EnvId) (other : p ≠ a) : mid.envs p = h.envs p :=
    elsewhere other
  have fk := (same k (fun eq => by subst k; rw [first] at live; contradiction)).trans live
  have fi := (same i ia).trans free
  have fj := (same j ja).trans fresh
  have ran : Runs δ h (blockStatement web [] [throwStatement web (.done (.value .null))]
      false (some (await web))) mid (.ok (.throw .null)) :=
    block_run (final := BlockExecution.enter h ctx stack a) top first .done at_store rfl
  obtain ⟨caught,restored,kept,wrote⟩ := catch_assignment (δ := δ) (r := web)
    (web := false) (waitFor := some (await web)) (strict := strict) (name := className)
    (thrown := .null) (ctx := ctx) (stack := stack) (h := mid)
    rfl fi fj ne (this_result lex fk fi fj ne)
  have code := (modes r path tail strict).2.2.2.2.2.2
  refine ⟨_,⟨_,code,?_⟩,restored.trans top.symm,?_,wrote⟩
  · let stmt := variableStatement web strict [.identifier className (some (.expression (rhs.eval r)))]
    let catcher := catchClause (some (Runtime.TryAudit.identifier className))
      (blockStatement web [] [stmt] false (some (await web)))
    let body := blockStatement web [] [throwStatement web (.done (.value .null))]
      false (some (await web))
    exact (Runtime.TryAudit.try_iff (δ := δ) (r := web) (body := body)
      (handler := some catcher) (cleanup := none)).mpr
      ⟨mid,.throw .null,_,.normal none,
        Runtime.TryAudit.record_iff.mpr (.inl ⟨_,ran,rfl⟩),
        (Runtime.TryAudit.record_iff (body := catcher .null) (r := web)).mpr
          (.inl ⟨_,caught,rfl⟩),rfl,rfl⟩
  · intro p e old
    have other : p ≠ a := fun eq => by subst p; rw [first] at old; contradiction
    exact kept p e ((same p other).trans old)

private def check (s : String) (on : Bool) : Option Bool :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩
  match SourceDecision.totalAccepted .script {catchVariables := on} src with
  | .no _ => none
  | .yes x _ =>
    some (x.contains .TryStatement && x.fold fun y rs =>
      match y with
      | .production .Statement _ _ [.production .TryStatement ..] =>
        Flow.Exceptions.Annex.test y && rs.all id
      | _ => rs.all id)

#guard check "function f(){try{}catch(x){var x=1;}}" false == none
#guard check "function f(){try{}catch(x){var x=1;}}" true == some true
#guard check "'use strict';try{}catch(x){var x=1;}finally{;}" true == some true
#guard check "function f(){try{}catch(x){try{}catch(y){var y=x;}var x=1;}}" true == some true
#guard check "function f(){try{}catch([x]){var x=1;}}" true == none
#guard check "function f(){try{}catch({x}){var x=1;}}" true == none
#guard check "function f(){try{}catch(x){let x=1;}}" true == none

end Checks.FunctionCatchAnnex
