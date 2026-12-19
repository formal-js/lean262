import Ecma262.Runtime.SimpleAudit
import Checks.PatternAudit

namespace Checks.SimpleAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.SimpleAudit
open Checks.ClassSyntax (binding className MatchNT)
open Checks.ASI (debuggerStmt debugger_insert debuggerToken cont nextYield)
open Checks.PatternAudit (thisT thisRhs rhs spacedThis)
open Ecma262.Grammar.ASI (semi)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def ret : Token := {text := [114,101,116,117,114,110]}
def brk : Token := {text := [98,114,101,97,107]}

def empty : Parse {} .EmptyStatement [] [semi] := by
  firstRule [semi]
  exact .word rfl .done

def expression : Parse {} .ExpressionStatement [] [thisT,semi] := by
  firstRule [thisT,semi]
  refine .look rfl ?_
  refine Derivation.call (part := [thisT]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact thisRhs (rest := [semi]) .done

def returns (flags : List Argument) : Parse {} .ReturnStatement flags [ret,spacedThis,semi] := by
  refine Derivation.call (part := [ret,spacedThis,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.noLT rfl ?_)) rfl .done
  refine Derivation.call (part := [spacedThis]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20 prefixRule [spacedThis] leaving [semi]
  exact .word (t := spacedThis) rfl .done

def bareReturn : Parse {} .ReturnStatement [.on .Yield,.on .Await] [ret,semi] := by
  firstRule [ret,semi]
  exact .word rfl (.word rfl .done)

def label : MatchNT .LabelIdentifier [binding] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := binding) ?_ .done) rfl .done
  exact Checks.ASI.SourceCheck.letter 67 rfl .done

def breakC : Parse {} .BreakStatement [] [brk,binding,semi] := by
  refine Derivation.call (part := [brk,binding,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.noLT rfl ?_)) rfl .done
  exact label (rest := [semi]) (.word rfl .done)

def continueC : Parse {} .ContinueStatement [] [cont,binding,semi] := by
  refine Derivation.call (part := [cont,binding,semi]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.noLT rfl ?_)) rfl .done
  exact label (rest := [semi]) (.word rfl .done)

variable {δ : Dispatch} {h mid final : Heap} {r : Realm} {out : Outcome Completion}

theorem explicit_empty (steps : Grammar.ASI.Steps {} .EmptyStatement [] [] src [semi] marks
    (Grammar.ASI.roles .other empty)) :
    marks = [false] ∧ src = [semi] := empty_is_written empty steps

theorem control :
    ScriptSyntax.translateBody r {} {} (root empty) = .ok (.body {code := .empty}) ∧
    ScriptSyntax.translateBody r {} {} (root expression) =
      .ok (.body {code := .expression rhs.code}) ∧
    ScriptSyntax.translateBody r {} {} (root breakC) =
      .ok (.body {code := .break (some className)}) ∧
    ScriptSyntax.translateBody r {} {} (root continueC) =
      .ok (.body {code := .continue (some className)}) := ⟨rfl,rfl,rfl,rfl⟩

theorem labels :
    Labels.inspect .nesting (root breakC) {} = false ∧
    Labels.inspect .nesting (root continueC) {inSwitch := true} = true ∧
    Labels.inspect .nesting (root continueC) {inIteration := true} = false ∧
    containsUndefinedBreakTarget (root breakC) [] = true ∧
    containsUndefinedBreakTarget (root breakC) [className] = false ∧
    containsUndefinedContinueTarget (root continueC) [] [className] = true ∧
    containsUndefinedContinueTarget (root continueC) [className] [] = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem return_modes :
    ScriptSyntax.translateBody r {} {} (root (returns [])) =
      .ok (.body {code := .return rhs.code}) ∧
    ScriptSyntax.translateBody r {} {} (root (returns [.on .Yield])) =
      .ok (.body {code := .return rhs.code}) ∧
    ScriptSyntax.translateBody r {} {} (root (returns [.on .Await])) =
      .ok (.body {code := .return rhs.code}) ∧
    ScriptSyntax.translateBody r {} {} (root (returns [.on .Yield,.on .Await])) =
      .ok (.body {code := .returnAwait rhs.code}) ∧
    ScriptSyntax.translateBody r {} {} (root bareReturn) =
      .ok (.body {code := .returnEmpty}) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem inserted_debugger :
    let tree := Grammar.ASI.restoreSpans [false,true] (root debuggerStmt)
    tree.span = [debuggerToken] ∧
    (compiled δ r {} {} [] false tree h final out ↔
      ∃ c, Runs δ h δ.host.debugAction final (.ok c) ∧ out = .ok c) := by
  intro tree
  refine ⟨Grammar.ASI.restored_root debuggerStmt debugger_insert .unchanged,?_⟩
  have layout : Layout .debugger (fun _ => false) tree none := .debugger rfl rfl
  obtain ⟨code,cert⟩ := certify (r := r) (opts := {}) (cfg := {}) (path := []) (tail := false)
    layout True.intro
  rw [cert.execution]
  cases cert.inputs
  rfl

theorem forced_break :
    Grammar.ASI.mandatory {} .BreakStatement [] [brk] nextYield rest := by
  apply mandatory_exit (x := .brk) (role := .other) (kind := none) rfl rfl
  refine .call (r := ⟨[(.Yield,false)],[.word [121,105,101,108,100]],.always⟩)
    (.tail _ (.head _)) ?_ trivial (.word rfl)
  intro p b h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem forced_return :
    Grammar.ASI.mandatory {} .ReturnStatement [] [ret] {thisT with lineBefore := true, leading := [10]}
      rest := by
  apply mandatory_exit (x := .ret) (role := .other) (kind := none) rfl rfl
  iterate 21
    refine Grammar.ASI.Reaches.call (r := ⟨[],_,.always⟩) (.head _) (by simp) trivial ?_
  exact .word rfl

theorem await_return {v : Value} {i : Nat}
    (operand : Runs δ h (evalValue r (rhs.eval r)) mid (.ok v))
    (ready : Runs δ mid (Interfaces.prepareAwait r v) final (.ok i)) :
    Suspends δ h (returnStatement r (some (rhs.eval r)) (some (await r))) final (.awaitAt i) resumed := by
  apply (async_suspend (e := rhs)).mpr
  rw [← ReferenceRecords.run_eval]
  exact .inr ⟨mid,v,operand,.inr ⟨i,ready,rfl,rfl⟩⟩

theorem unresolvable {n : JSString} :
    Runs δ h (returnStatement r (some (.done (.ref ⟨.unresolved n,true⟩))) (some (await r))) final out ↔
      final = h ∧ out = .error (.fault .referenceError) := EnvironmentRecords.finish_iff

end Checks.SimpleAudit
