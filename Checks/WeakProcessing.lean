import Ecma262.Runtime.WeakProcessing

namespace Checks.WeakProcessing
open Ecma262 Ecma262.Runtime Ecma262.Runtime.WeakProcessing

variable {δ : Dispatch} {h h' : Heap} {o callback : ObjectId}

def registry (callback : ObjectId) (cells : List FinalizationCell) : Cell :=
  {base := Ordinary.create none, finalization := some ⟨{callback},cells⟩}

theorem collect_all_at_once (v held key : Value) (c : Cell)
    (ref : c.weakRefTarget = some (some v))
    (map : c.weakMapData = some [some (v,held)])
    (set : c.weakSetData = some [some (v,())])
    (reg : c.finalization = some ⟨{callback},[⟨some v,held,some key⟩]⟩) :
    let cleared := clearCell [v] c
    cleared.weakRefTarget = some none ∧ cleared.weakMapData = some [none] ∧
    cleared.weakSetData = some [none] ∧
    cleared.finalization = some ⟨{callback},[⟨none,held,some key⟩]⟩ := by
  simp [clearCell,clearTarget,clearEntries,clearRegistry,ref,map,set,reg,Option.filter]
  exact ⟨rfl,rfl⟩

theorem kept_until_boundary (v : Value) (w : World) (a : Nat) (valid : ValidFuture)
    (kept : (w a).keptAlive = h.keptAlive ++ [v]) (xs : Targets) (mem : v ∈ xs) :
    live valid w xs :=
  kept_is_live (a := a) mem (by simp [kept])

theorem cleanup_optional (held : Value)
    (found : h.objects o = some (registry callback [⟨none,held,none⟩])) :
    Runs δ h (cleanupFinalizationRegistry o) h (.ok ()) := by
  refine .step (.read found) (.step .resolve ?_)
  exact .loop (.stop (.step (.read found) (.step .resolve (.step .stopCleanup .done)))) .done

theorem remove_before_callback (v held : Value) (f : Cell)
    (found : h.objects o = some (registry callback [⟨some v,.null,none⟩,⟨none,held,none⟩]))
    (fn : (h.set o (registry callback [⟨some v,.null,none⟩])).objects callback = some f)
    (callable : f.callable)
    (invocation : Executes δ (h.set o (registry callback [⟨some v,.null,none⟩]))
      (.invoke callback (.call .undefined [held])) h' (.error e)) :
    Runs δ h (cleanupFinalizationRegistry o) h' (.error e) := by
  refine .step (.read found) (.step .resolve (.loop (.abrupt (err := e) ?_) .done))
  refine .step (.read found) (.step .resolve ?_)
  refine .step (.chooseCleared (i := 1) (cell := ⟨none,held,none⟩) rfl rfl) ?_
  refine .step .resolve (.step (.write found) (.step (.read fn) ?_))
  simp only [Program.bind,callable]
  exact .step invocation .done

end Checks.WeakProcessing
