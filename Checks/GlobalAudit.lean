import Ecma262.Runtime.GlobalAudit
import Ecma262.Runtime.FunctionExecution

namespace Checks.GlobalAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.GlobalAudit

def fn (s : JSString) (i : Nat) : VarScoped := .function s (fun _ _ => .done ⟨i⟩)
def ds : List VarScoped := [fn (lit "f") 1, fn (lit "g") 2, .binding [lit "f",lit "x",lit "x"],
  fn (lit "f") 3, .binding [lit "y",lit "g",lit "x"]]

theorem last_wins :
    indices (winners ds) = [1,3] ∧
    names (winners ds).reverse = [lit "f",lit "g"] ∧
    requiredVars (names (winners ds)) ds = [lit "x", lit "x", lit "y", lit "x"] ∧
    (requiredVars (names (winners ds)) ds).eraseDups = [lit "x",lit "y"] :=
  ⟨rfl,rfl,rfl,rfl⟩

def locked : Property := ⟨.data .undefined false,false,false⟩
def fixed : Cell := {base := (Ordinary.create none).put (key "undefined") locked}

/-- A global lexical declaration fails on a non-configurable own property
before the next declaration or body can execute. -/
theorem blocked (r : Realm) (id : Nat) (h : Heap) (s : BodyCode) (o : ObjectId)
    (bindings : s.lexical = ⟨lit "undefined",false⟩ :: rest)
    (found : h.envs r.globalEnv = some (.global (GlobalEnv.create obj thisVal)))
    (cell : h.objects obj = some fixed) (unused : h.objects o = none) :
    Runs (ecmaDispatch r) h (scriptEvaluation r id s)
      (h.set o (errorCell (r.errorProto (.native .syntaxError)))) (.ok (.throw (.object o))) := by
  apply declaration_fault (fault := .syntaxError) (m := entered h r id) _ unused
  rw [bindings]
  apply restricted_name (h := entered h r id) (g := GlobalEnv.create obj thisVal) (d := locked) found rfl _ rfl
  exact ⟨fixed,.done (some locked),cell,rfl,.done⟩

def revoked : Cell := {base := Ordinary.create none, flavor := .proxy none}

/-- A revoked proxy as global object throws a TypeError at the same point,
even if all later declarations would have been legal. -/
theorem proxy_global (r : Realm) (id : Nat) (h : Heap) (s : BodyCode) (o : ObjectId)
    (bindings : s.lexical = b :: rest)
    (found : h.envs r.globalEnv = some (.global (GlobalEnv.create obj thisVal)))
    (cell : h.objects obj = some revoked) (unused : h.objects o = none) :
    Runs (ecmaDispatch r) h (scriptEvaluation r id s)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.ok (.throw (.object o))) := by
  apply declaration_fault (fault := .typeError) (m := entered h r id) _ unused
  rw [bindings]
  apply trap (h := entered h r id) (g := GlobalEnv.create obj thisVal) found rfl
  exact ⟨revoked,.raise .typeError,cell,rfl,.done⟩

end Checks.GlobalAudit
