import Ecma262.Runtime.Modules
import Ecma262.Runtime.ModuleLoading

namespace Checks.Modules
open Ecma262 Ecma262.Runtime Ecma262.Grammar

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable (r : Realm) (δ : Dispatch) (h : Heap) (m : ModuleId) (env : EnvId)

def emptyParse (c : Config) : Parse c .Module [] [] := by
  refine Derivation.call (part := []) (ts := []) (r := ⟨[],[.opt (.call .ModuleBody [])],.always⟩)
    ?_ (by simp) (.skip .done) rfl .done
  simp [productions, rulesModule]

def emptyTree := root (emptyParse (ModuleBody.cfg r))

theorem parsed : ASI.RefinedText (ModuleBody.cfg r) .Module [] [] (emptyTree r) :=
  .parsed (.eof (.inl rfl)) (emptyParse _) .finish ⟨.unchanged,rfl⟩

def emptyRecord : ModuleRecord :=
  {realm := r,code := .source (emptyTree r) {} false}

theorem parse_empty_module (fresh : h.modules m = none) :
    Runs δ h (parseModule r []) (h.setModule m (emptyRecord r)) (.ok m) := by
  exact .step (.parse (parsed r)) (.step (.newModule fresh) .done)

def initialized : ModuleRecord :=
  {emptyRecord r with status := .linking,environment := some env,context := some (moduleContext r m env 0)}

def withEnv : Heap := {h with
  envs := fun i => if i = env then some (.module (.create r.globalEnv)) else h.envs i,
  envsBounded := h.envsBounded.update env (.module (.create r.globalEnv))}

theorem initialize_empty_module (found : h.modules m = some {emptyRecord r with status := .linking})
    (fresh : h.envs env = none) :
    Runs δ h (initializeModuleEnvironment m)
      ((withEnv r h env).setModule m (initialized r m env)) (.ok ()) := by
  refine .step (.readModule found) (.step (.newEnv fresh) (.step (.writeModule found) ?_))
  refine .step (.readModule (x := {emptyRecord r with status := .linking,environment := some env}) (by simp [Heap.setModule])) ?_
  refine .step (.writeModule (old := {emptyRecord r with status := .linking,environment := some env}) (by simp [Heap.setModule])) ?_
  refine .step .contexts (.step .replaceContexts (.step .replaceContexts ?_))
  have overwrite (a b : ModuleRecord) :
      ((withEnv r h env).setModule m a).setModule m b = (withEnv r h env).setModule m b := by
    unfold Heap.setModule
    congr 1
    funext i
    split <;> simp_all
  change Runs δ (((withEnv r h env).setModule m {emptyRecord r with status := .linking,environment := some env}).setModule m (initialized r m env)) (.endWith (.ok ())) _ _
  rw [overwrite]
  exact .done

theorem execute_empty_module
    (found : h.modules m = some {initialized r m env with status := .evaluating})
    (live : h.envs env = some (.module (.create r.globalEnv))) :
    Runs δ h (executeModule m none) h (.ok ()) := by
  refine .step (.readModule found) (.step .resolve (.step .resolve ?_))
  refine .step .contexts (.step .replaceContexts ?_)
  refine .step (.readEnv live) (.step .resolve ?_)
  exact .step .replaceContexts .done

theorem synthetic_default (fresh : h.modules m = none) (v : Value) :
    Runs δ h (createDefaultExportSyntheticModule r v)
      (h.setModule m {realm := r,code := .defaultExport v}) (.ok m) :=
  .step (.newModule fresh) .done

end Checks.Modules
