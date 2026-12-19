import Ecma262.Runtime.StatementAudit.Switch
import Checks.SwitchAudit

namespace Checks.SwitchSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime SourceCode ScriptSyntax StatementAudit LoopAudit
open StatementAudit.Switch

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {s : Site} {n y : Node}

/-- Empty statements, debugger statements, and unlabelled breaks add
no clause translation obligations. The discriminant and selectors
still have to produce expression code at their own source paths. -/
theorem basic (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .SwitchStatement)
    (expressions : ∀ {p t v ns}, Visit r n s p (.production .Expression t v ns) →
      ∃ e, compile r opts (.production .Expression t v ns) p (config r (base r) n) false =
        .ok (.expr e))
    (basic : ∀ {p t v ns}, Visit r n s p (.production .StatementList t v ns) →
      ∀ z pos child, Direct (.production .StatementList t v ns) p z pos →
        Focus (base r) .StatementListItem z pos false child →
        ∀ k, child.tree.symbol = some k →
          k = .BreakStatement ∨ k = .EmptyStatement ∨ k = .DebuggerStatement) :
    Local r opts (config r (base r) n) y s := by
  apply local_of_reduced ok req
  refine ⟨expressions,?_⟩
  intro p t v ns visit z pos child d focus _ _ _ _ k pendingTag tag
  rcases basic visit z pos child d focus k tag with rfl|rfl|rfl <;> contradiction

/-- The selector groups on the two sides of default retain the order
of their own lexical names and share the single checked scope. -/
theorem names (a b c : JSString) (e : IR.Exp) (run : IR.Stmt) :
    let p := fun x => ({code := run,lexical := [⟨x,false⟩]} : ScriptBody)
    let items := allParts [(e,p a)] (some (p b)) [(e,p c)]
    Blocks.lex items = [a,b,c] ∧ Blocks.vars items = [] := by
  exact ⟨rfl,rfl⟩

theorem distinct_scope (name : JSString) (e : IR.Exp) (run : IR.Stmt) :
    let p : ScriptBody := {code := run,lexical := [⟨name,false⟩]}
    switchBlock false [(e,p)] (some p) [] = .error .syntaxError := by
  intro p
  have duplicate : ¬[name,name].Nodup := by simp
  change (if (!decide [name,name].Nodup || [name,name].any ([] : List JSString).contains) = true
      then throw Syntax.Gap.syntaxError else _) = _
  rw [ite_eq_left (by simp [duplicate])]; rfl

theorem control (r : Realm) (cfg : Config) (test : Syntax.Expr) (cases : IR.Cases)
    (run : IR.Stmt) (vars : List JSString) :
    let body : ScriptBody := {code := run,freeBreak := true,variables := [.binding vars]}
    let output := Switch.result r cfg test [body] cases
    output.freeBreak = false ∧ output.freeContinue = false ∧
      output.usingDecl = false ∧ output.variables.flatMap IR.VarDecl.names = vars := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change vars ++ [] = vars
  exact List.append_nil _

/-- The sample has a default between two ordinary case clauses. -/
example (r : Realm) :
    let node := root Checks.SwitchAudit.sample
    let p := Checks.SwitchAudit.samplePlan
    compile r {} node [] {} false =
      .ok (.body (p.statement Checks.SwitchAudit.falseCode (Runtime.SwitchAudit.legacy r {}))) := by
  have replace : r = Checks.SwitchAudit.withBrowser r r.browser := rfl
  rw [replace]
  generalize r.browser = b
  cases b <;> rfl

end Checks.SwitchSupport
