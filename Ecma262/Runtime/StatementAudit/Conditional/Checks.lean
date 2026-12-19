module

public import Ecma262.Runtime.StatementAudit.Conditional.Grammar

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode StrictMode AnnexC StatementErrors

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg : Config} {n y x : Node} {s : Site}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {f : Features}

theorem synthetic (ok : Accepted .script f src n)
    (req : Target r n s) : syntheticBlocks s.tree = .ok () := by
  have passes := ok.errors
  unfold check checkMode at passes
  have checked := ((sequence_ok _ _).mp passes).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have statements := checked.2.1
  unfold validStatements at statements
  simp only [stable,complete,ite_true] at statements
  have checks := checked_at (strict := scriptIsStrict n) statements req.occurrence
  have inherit : (Entry.script.origin.initial n || (Entry.script.config f).moduleGoal ||
      hasUseStrictDirective n) = scriptIsStrict n := by
    simp [scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]
  simp only [inherit] at checks
  have localOk := checks (req.strict)
  rw [sequence_ok] at localOk
  have guard := localOk.2
  rw [req.tag] at guard
  exact guard

theorem checked (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Target r n s) :
    accepted r opts (config r (base r) n) s.tree = .ok () := by
  have localOk := (local_checked ok req.occurrence (req.strict)).1
  simpa [accepted,base,config,Entry.config,Entry.goal,sourceFeatures,
    show (NT.Script == NT.Module) = false from rfl] using localOk

def Permitted (cfg : Config) := (cfg.strict || !cfg.annexB || cfg.moduleGoal) = false

theorem legacy (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Target r n s) (m : x ∈ s.tree.children)
    (fn : x.symbol = some .FunctionDeclaration) : Permitted (config r (base r) n) := by
  have valid := checked ok req
  have some : (direct s.tree .FunctionDeclaration).isSome = true := by
    unfold direct
    rw [List.find?_isSome]
    exact ⟨_,m,by rw [fn];rfl⟩
  simp only [accepted,validStatementNode,req.tag,config,base,Bool.or_self,Bool.or_false,some] at valid
  unfold Permitted config base
  cases rb : r.browser <;> cases st : scriptIsStrict n <;> rw [rb,st] at valid <;>
    first | rfl | contradiction

structure Visit (r : Realm) (n : Node) (s : Site) (i : Nat) (x : Node) : Prop where
  child : s.tree.children[i]? = some x
  original : Called (base r) x
  found : occurrence n (i::s.path).reverse = some x
  inherited : Inherit n (i::s.path) x

theorem visit (req : Target r n s)
    (leaf : s.tree = .production .IfStatement ts ρ xs)
    (index : xs[i]? = some (.production k us σ ys)) :
    Visit r n s i (.production k us σ ys) := by
  have p := layout req leaf
  have child : s.tree.children[i]? = some (.production k us σ ys) := by rw [leaf];exact index
  refine ⟨child,p.calls _ (List.mem_of_getElem? index) _ _ _ _ rfl,
    by rw [List.reverse_cons];exact occurrence_child req.occurrence child,?_⟩
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,req.inheritance,leaf,List.singleton_append]
  simp only [atPath,Node.children,index]
  cases outer <;> rfl

end Ecma262.Runtime.StatementAudit.Conditional
