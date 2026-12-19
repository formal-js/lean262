import Ecma262.Runtime.SourceSuccess
import Checks.ParseScript
import Checks.Modules

namespace Checks.SourceSuccess
open Ecma262 Ecma262.Runtime Ecma262.Grammar
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable (r : Realm) (δ : Dispatch) (h : Heap) (opts : ScriptSyntax.Options)
    (host : Option Nat)

include δ in
theorem empty_script (id : Nat) (fresh : h.scripts id = none) :
    let h' := ParseScript.saved h id (ParseScript.emptyRecord r host)
    ∃ tree, SourceCode.Accepted .script (sourceFeatures r {}) [] tree ∧
      h'.scripts id = some ⟨r,tree,host⟩ := by
  obtain ⟨tree,accepted,_,stored⟩ := Runtime.SourceSuccess.script
    (ParseScript.empty_script r δ h id host fresh)
  exact ⟨tree,accepted,stored⟩

include δ in
theorem empty_module (id : ModuleId) (fresh : h.modules id = none) :
    let h' := h.setModule id (Modules.emptyRecord r)
    ∃ tree code, SourceCode.Accepted .module (sourceFeatures r {}) [] tree ∧
      ModuleBody.compile r tree = .ok code ∧
      h'.modules id = some (Runtime.SourceSuccess.record r none tree code) := by
  obtain ⟨tree,code,accepted,compile,_,stored⟩ := Runtime.SourceSuccess.module_code
    (Modules.parse_empty_module r δ h id fresh)
  exact ⟨tree,code,accepted,compile,stored⟩

theorem dynamic_import (fn : ObjectId) (op : ImportClosure) (recv : Value) (args : List Value) :
    builtinCall r fn (.importClosure op) recv args opts =
      dynamicImportClosure r (fun id => linkModule id opts)
        (fun realm id => evaluateModule realm id opts) op args := rfl

theorem async_module (fn : ObjectId) (m : ModuleId) (recv : Value) (args : List Value) :
    builtinCall r fn (.moduleFulfilled m) recv args opts =
      moduleFulfilled r (fun id cap => executeModule id cap opts) m := rfl

theorem indirect_eval (fn : ObjectId) (v recv : Value) (args : List Value) :
    builtinCall r fn .eval recv (v :: args) opts = performEval r v false false opts := rfl

namespace Catch

/-- Module grammar for `try{}catch(x){var x;}`. The two bindings have
different leading trivia but identical StringValue. -/
def cfg : Config := {strict := true, moduleGoal := true}
def token (text : Source) : Token := {text}
def x (leading : Source := []) : Token := {text := [120],leading}
def left := token [123]
def right := token [125]
def semi := token [59]
def decl := [token [118,97,114],x [32],semi]
def handler := [token [99,97,116,99,104],token [40],x [],token [41],left] ++ decl ++ [right]
def tokens := [token [116,114,121],left,right] ++ handler

abbrev MatchNT (c : Config) (nt : NT) (tokens : Stream) :=
  ∀ {ρ args rest out body}, Derivation c (productions c) ρ body rest out →
    Derivation c (productions c) ρ (.call nt args :: body) (tokens ++ rest) out

def binding {c : Config} (leading : Source) : MatchNT c .BindingIdentifier [x leading] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x leading]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [x leading]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := x leading) ?_ .done) rfl .done
  iterate 4 refine Derivation.call (part := input [120]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact .char rfl .done

def varList {c : Config} : MatchNT c .StatementList decl := by
  intro ρ args rest out body next
  refine Derivation.call (part := decl) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := decl) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := decl) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := decl) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := [x [32]]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [x [32]]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact binding [32] (.skip .done)

/-- The Statement is valid for each of the Yield, Await and Return
settings used by the four dynamic function bodies. -/
def statement {c : Config} {ρ args} :
    Derivation c (productions c) ρ [.call .Statement args] tokens [] := by
  refine Derivation.call (part := tokens) (ts := [])
    (r := ⟨[],[.call .TryStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by simp [productions,rulesStatement]) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := [left,right]) (ts := handler) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip (.word rfl .done))) rfl ?_
  refine Derivation.call (part := handler) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl ?_)) rfl .done
  refine Derivation.call (part := [x []]) (ts := [token [41],left] ++ decl ++ [right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (binding [] .done) rfl (.word rfl ?_)
  refine Derivation.call (part := [left] ++ decl ++ [right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  exact varList (rest := [right]) (.word rfl .done)

def parsed : Parse cfg .Module [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 2 refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact statement

def legacy : ScriptSyntax.Options := {legacyCatchVar := true}

theorem catch_var_disabled :
    SourceCode.check .module (sourceFeatures {r with browser := false} {}) (root parsed) =
        .error .syntaxError ∧
    ModuleBody.compile {r with browser := false} (root parsed) = .error .syntaxError :=
  ⟨rfl,rfl⟩

theorem catch_var_enabled :
    SourceCode.check .module (sourceFeatures {r with browser := false} legacy) (root parsed) =
        .ok () ∧
    (ModuleBody.compile {r with browser := false} (root parsed) legacy).toOption.isSome = true :=
  ⟨rfl,rfl⟩

end Catch
end Checks.SourceSuccess
