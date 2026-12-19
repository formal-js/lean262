import Ecma262.Runtime.StatementAudit.Exceptions
import Checks.TryAudit

namespace Checks.TrySupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.StatementAudit
open StatementAudit.Exceptions
open Checks.ClassSyntax (MatchNT binding bindingC left right className varToken semi)
open Checks.ASI (lp rp)
open Checks.PatternAudit (lb rb)
open Checks.TryAudit (tryTok catchTok blank allParts)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

theorem discharged {r : Realm} {opts : ScriptSyntax.Options} {n y : Node} {s : Site}
    (ok : SourceCode.Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .TryStatement)
    (empty : s.tree.contains .StatementList = false)
    (plain : s.tree.contains .BindingPattern = false) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req rfl (ready_empty empty plain)

theorem concrete (r : Realm) (opts : ScriptSyntax.Options) (n y : Node) (path : List Nat) :
    Ready r opts n y ⟨root allParts,path,false⟩ .TryStatement :=
  ready_empty rfl rfl

def blockTokens := [left,varToken,binding,semi,right]

def declaration : MatchNT .Block blockTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := blockTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl next
  refine Derivation.call (part := [varToken,binding,semi]) (ts := right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [varToken,binding,semi] leaving (right :: rest)
  refine Derivation.call (part := [varToken,binding,semi]) (ts := right :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule [varToken,binding,semi] leaving (right :: rest)
  refine .word rfl ?_
  refine Derivation.call (part := [binding]) (ts := semi :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding] leaving (semi :: right :: rest)
  exact bindingC (rest := semi :: right :: rest) (.skip .done)

def simple : MatchNT .CatchParameter [binding] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact bindingC (rest := rest) .done

def singlePattern : MatchNT .CatchParameter [lb,binding,rb] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lb,binding,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  refine Derivation.call (part := [lb,binding,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,binding,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := [binding]) (ts := rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding] leaving (rb :: rest)
  refine .skip ?_
  iterate 2 prefixRule [binding] leaving (rb :: rest)
  exact bindingC (rest := rb :: rest) (.skip .done)

def clause (xs : Grammar.Stream) := catchTok :: lp :: (xs ++ rp :: blockTokens)

def conflict {xs} (param : MatchNT .CatchParameter xs) :
    Parse {} .TryStatement [] (tryTok :: left :: right :: clause xs) := by
  rw [← List.append_nil (tryTok :: left :: right :: clause xs)]
  refine Derivation.call (part := tryTok :: left :: right :: clause xs) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  rw [List.append_nil]
  refine .word rfl (blank (rest := clause xs) ?_)
  rw [← List.append_nil (clause xs)]
  refine Derivation.call (part := clause xs) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  rw [List.append_nil]
  exact .word rfl (.word rfl (param (rest := rp :: blockTokens)
    (.word rfl (declaration (rest := []) .done))))

def legacy : ScriptSyntax.Options := {legacyCatchVar := true}

/-- `try {} catch(C) { var C; }` contributes only the var declaration.
Switching to `catch([C])` keeps BoundNames identical and disables the
catch-identifier exception. -/
theorem legacy_policy (realm : Realm) :
    let r := {realm with browser := false}
    let t := root (conflict simple)
    let u := root (conflict singlePattern)
    varDeclaredNames t = .ok [className] ∧ varDeclaredNames u = .ok [className] ∧
    validStatements {} false false t = .error .syntaxError ∧
    validStatements {} false true t = .ok () ∧
    validStatements {} false true u = .error .syntaxError ∧
    ScriptSyntax.translateBody r {} {} t = .error .syntaxError ∧
    ScriptSyntax.translateBody r {} legacy u = .error .syntaxError ∧
    ∃ body, ScriptSyntax.translateBody r {} legacy t = .ok (.body body) ∧
      body.variables.flatMap IR.VarDecl.names = [className] ∧ body.lexical = [] := by
  intro r t u
  let vars := ScriptSyntax.variables false [([className],.identifier className none)]
  let program := (Runtime.TryAudit.Arms.caught (Blocks.result false [vars])
      (some (.binding className))).program (Blocks.result false [])
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,program,rfl,rfl,rfl⟩

end Checks.TrySupport
