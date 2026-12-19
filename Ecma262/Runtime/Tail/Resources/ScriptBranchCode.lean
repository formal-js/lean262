module

public import Ecma262.Runtime.Tail.Resources.Branch
public import Ecma262.Runtime.SourceRejection

@[expose] public section

/-! Script-level proper tail calls. The caller's x is a pre-existing global
lexical binding. Inside the arrow x is its own newly initialized parameter.
The script and the closure have distinct runtime code paths. -/
namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Grammar Branch
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def inputArgs (r : Realm) := argumentListEvaluation r [.single readX]
def outerCall (r : Realm) := CallAudit.evaluate r true false readF (inputArgs r)
def directive : ScriptBody :=
  {code := .expression (.literal (.string (lit "use strict")))}

def declaration (t : OrdinaryFunctionSyntax) : ScriptBody :=
  {code := .lexical true none [.identifier keyF (some (ScriptSyntax.arrowExpression t).code)],
   lexical := [⟨keyF,true⟩],blockScope := some [.lexical [keyF] true]}

/-- `F(x)` in strict code, not in tail position. -/
def callCode : IR.Exp := .call (.identifier keyF true) [.single (.identifier keyX true)] true false

theorem callCode_denote (r : Realm) : callCode.denote r = outerCall r := rfl

def program (t : OrdinaryFunctionSyntax) : ScriptBody :=
  ScriptBody.list [directive,declaration t,{code := .expression callCode}]

def function (r : Realm) (t : OrdinaryFunctionSyntax) (i : Nat) (h : Heap) :=
  ArrowAudit.closure h (scriptContext r i) r.globalEnv t

structure SourceProgram (r : Realm) (src : Source) (tree : Node) (t : OrdinaryFunctionSyntax) :
    Prop where
  checked : SourceCode.Accepted .script (sourceFeatures r {}) src tree
  translated : ScriptSyntax.translatedScript r {} {annexB := r.browser} tree = .ok (program t)
  call : ∀ i h, Compiled {} r (function r t i h)

def stored (h : Heap) (r : Realm) (tree : Node) (i : Nat) : Heap :=
  {h with scripts := fun j => if j = i then some ⟨r,tree,none⟩ else h.scripts j
          importHistory := fun ref => if ref = .script i then {} else h.importHistory ref}

variable {h : Heap} {r : Realm} {t : OrdinaryFunctionSyntax} {src : Source} {tree : Node}
  {i : Nat} {δ : Dispatch}

theorem SourceProgram.parse (code : SourceProgram r src tree t) (fresh : h.scripts i = none) :
    Runs δ h (parseScript r (.points src)) (stored h r tree i) (.ok (.ok i)) := by
  have read : Runs δ h (parseScriptCode r (.points src) {}) h (.ok tree) := by
    apply SourceRejection.afterAccepted (next := SourceRejection.afterScript r {}) code.checked
    unfold SourceRejection.afterScript
    rw [code.translated]
    exact .done
  have work : Runs δ h (do
      let n ← parseScriptCode r (.points src) {}
      Program.issue (.newScript ⟨r,n,none⟩)) (stored h r tree i) (.ok i) :=
    read.bind_normal (.step (.newScript fresh) .done)
  exact work.capture.bind_normal .done

theorem SourceProgram.record (code : SourceProgram r src tree t)
    (done : Runs δ (stored h r tree i) (scriptEvaluation r i ((program t).denote r)) f answer) :
    Runs δ (stored h r tree i) (evaluateScriptRecord i) f answer := by
  have live : (stored h r tree i).scripts i = some ⟨r,tree,none⟩ := by simp [stored]
  apply (GlobalAudit.evaluated (δ := δ) (record := ⟨r,tree,none⟩)
    (opts := {}) live code.translated).mpr
  rw [← GlobalAudit.run_script]
  exact done

end Ecma262.Runtime.Tail.Resources.ScriptBranch
