module

public import Ecma262.Runtime.SourceRejection.Errors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! ParseModule (sec-parsemodule) records ModuleRequests in the fresh
module record. This step precedes FinishLoadingImportedModule and its
graph or dynamic-import continuation. Neither reporting a syntax error
nor storing the record services any pending host load. -/

namespace Ecma262.Runtime.SourceModuleQueue
open Grammar SourceCode SourceSuccess SourceRejection

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {δ : Dispatch} {h f : Heap} {r : Realm} {source : SourceText}
    {host : Option Nat} {opts : ScriptSyntax.Options} {id : ModuleId}

private def Stored (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .newModule m, .ok id => h.modules id = none ∧ f = h.setModule id m
  | _, _, _ => True

private theorem stored {cmd : Command α} {out : Outcome α}
    (effect : Executes δ h cmd f out) : Stored h f cmd out := by
  cases effect <;> try exact True.intro
  case newModule fresh => exact ⟨fresh,rfl⟩

private theorem store {m : ModuleRecord}
    (run : Runs δ h (Program.issue (.newModule m)) f (.ok id)) :
    h.modules id = none ∧ f = h.setModule id m := by
  cases run with
  | step cmd next =>
    cases next
    exact stored cmd

/-- The success branch specifies the entire final heap, including its
untouched fields. All validation and translation precede allocation. -/
theorem success_iff :
    Runs δ h (parseSourceModule r source host opts) f (.ok (.ok id)) ↔
      ∃ tree code, Accepted .module (sourceFeatures r opts) source.pointsOf tree ∧
        ModuleBody.compile r tree opts = .ok code ∧ h.modules id = none ∧
        f = h.setModule id (record r host tree code) := by
  constructor
  · intro run
    have work := reported run
    cases work with
    | step cmd rest =>
      have data := evidence cmd
      rename_i mid response
      cases response with
      | error => exact False.elim data
      | ok value =>
        cases value with
        | none => cases rest
        | some tree =>
          change mid = h ∧ ASI.RefinedText (ModuleBody.cfg r) .Module [] source.pointsOf tree at data
          obtain ⟨rfl,parsed⟩ := data
          simp only [Program.bind,parsed.ready,ite_true] at rest
          obtain ⟨_,_,lits,tail⟩ := bind_ok rest
          obtain ⟨rfl,regular⟩ := sourceValidated lits
          obtain ⟨_,_,checks,finish⟩ := bind_ok tail
          obtain ⟨rfl,ok⟩ := checked checks
          split at finish
          · exact False.elim (no_syntax_failure finish)
          · rename_i code compiled
            exact ⟨tree,code,accepted parsed ok regular,compiled,store finish⟩
  · rintro ⟨tree,code,ok,compiled,fresh,rfl⟩
    have work : Runs δ h (parseModule r source.pointsOf host opts)
        (h.setModule id (record r host tree code)) (.ok id) := by
      apply afterAccepted (next := afterModule r opts host) ok
      unfold afterModule
      rw [compiled]
      exact .step (.newModule fresh) .done
    exact Runs.bind_normal work.capture .done

/-- ParseText accepts a String or a sequence of code points. For both
input forms only the diagnostic object is allocated on rejection. -/
theorem failure_iff :
    Runs δ h (parseSourceModule r source host opts) f (.ok (.error errors)) ↔
      Reported r h f errors ∧
      Cause .module (sourceFeatures r opts) source.pointsOf (ModuleError r opts) :=
  moduleError_iff (src := source.pointsOf)

/-- Both deferred request queues, including their order and payloads,
are preserved for every completed parse under an arbitrary dispatch. -/
theorem preserved (run : Runs δ h (parseSourceModule r source host opts) f (.ok result)) :
    f.loadRequests = h.loadRequests ∧ f.dynamicRequests = h.dynamicRequests := by
  cases result with
  | ok id =>
    obtain ⟨_,_,_,_,_,rfl⟩ := success_iff.mp run
    exact ⟨rfl,rfl⟩
  | error errors =>
    rw [(failure_iff.mp run).1.wrote]
    exact ⟨rfl,rfl⟩

theorem js (run : Runs δ h (parseSourceModule r source) f (.ok result)) :
    f.loadRequests = h.loadRequests ∧ f.dynamicRequests = h.dynamicRequests :=
  preserved run

end Ecma262.Runtime.SourceModuleQueue
