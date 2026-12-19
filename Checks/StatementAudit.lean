import Ecma262.Runtime.StatementAudit
import Checks.ParseScript

namespace Checks.StatementAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.StatementAudit

variable (δ : Dispatch) (h : Heap) (value : Value)

def resultItem (v : Value) : Statement := .done (.normal (some v))

/-- The empty items of a StatementList never lose a preceding value. -/
theorem empties (n : Nat) (v : Option Value) :
    Through δ h v (List.replicate n emptyStatement) h v := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (w := none) .done ih

theorem preserved (n : Nat) :
    Runs δ h (sequence (resultItem value :: List.replicate n emptyStatement)) h
      (.ok (.normal (some value))) :=
  normal_iff.mpr (.cons (w := some value) .done (empties δ h n _))

/-- The target is preserved and the empty value on the abrupt
completion is filled. The unvisited suffix can be arbitrary. -/
theorem leaves (t : Option JSString) (later : List Statement) :
    Runs δ h (sequence (resultItem value :: emptyStatement :: breakStatement t :: later)) h
      (.ok (.breakLoop (some value) t)) := by
  apply (exit_iff (res := .ok (.breakLoop (some value) t)) True.intro).mpr
  exact ⟨[resultItem value,emptyStatement],breakStatement t,later,h,some value,
    .ok (.breakLoop none t),rfl,.cons (w := some value) .done
      (.cons (w := none) .done .nil),.done,True.intro,rfl⟩

theorem first_error (later : List Statement) :
    Runs δ h (sequence (resultItem value :: .raise .rangeError :: later)) h
      (.error (.fault .rangeError)) := by
  apply (exit_iff (res := .error (.fault .rangeError)) True.intro).mpr
  exact ⟨[resultItem value],.raise .rangeError,later,h,some value,.error (.fault .rangeError),
    rfl,.cons (w := some value) .done .nil,.done,True.intro,rfl⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Actual source without the final semicolon. The parse allocates the
Script Record. The later evaluation starts in that updated heap. -/
theorem debugger_record (r : Realm) (id : Nat) (host : Option Nat)
    (fresh : h.scripts id = none) (web : r.browser = false)
    (disabled : δ.host.debugAction = .done (.normal none)) :
    let stored := ParseScript.saved h id ⟨r,ParseScript.debuggerTree,host⟩
    ∃ body parts, Assembly {annexB := r.browser} r {} ParseScript.debuggerTree body parts ∧
      StatementAudit.evaluate δ r id body parts stored stored (.ok (.normal (some .undefined))) := by
  intro stored
  obtain ⟨parsed,_,ran⟩ := ParseScript.debugger_script r δ h id host fresh web disabled
  obtain ⟨n,s,parts,_,_,found,plan,work⟩ := StatementAudit.record parsed
  have live : stored.scripts id = some ⟨r,ParseScript.debuggerTree,host⟩ := by
    simp [stored,ParseScript.saved]
  have eq := found.symm.trans live
  cases eq
  exact ⟨s,parts,plan,by rw [←work δ stored found]; exact ran⟩

end Checks.StatementAudit
