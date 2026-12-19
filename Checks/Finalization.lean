import Checks.Constructors
import Ecma262.Runtime.Finalization

namespace Checks.Finalization
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.Finalization Runtime.Finalization.Reentry
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Install the two bound functions and the already-cleared cells at fresh
addresses above a bootstrapped realm. All three job executions share the
same installed call and unregister entries and the same starting heap. -/
theorem startup (p : Policies) (ordinary : p.browser = false) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
    ∃ fn method : ObjectId,
      let reg : ObjectId := ⟨b.next⟩
      let cb : ObjectId := ⟨b.next+1⟩
      let held : ObjectId := ⟨b.next+2⟩
      let err : ObjectId := ⟨b.next+3⟩
      let h := setup r b.heap b.next fn method
      let runs := JobSchedule.RunJob (hostJobs r) r.agentSignifier (queued h reg) (.cleanup reg)
      let bad := failed h r reg cb held err
      Links r h reg fn method cb held ∧
      runs h ∧ runs (emptied h r reg cb) ∧ runs (report bad (.object err)) ∧
      (emptied h r reg cb).objects reg = some (registry r cb []) ∧
      bad.objects reg = some (registry r cb [first held]) ∧
      bad.objects err = some (typeError r) ∧
      (report bad (.object err)).cleanupErrors = h.cleanupErrors ++ [.object err] := by
  intro r
  obtain ⟨a,b,boot,_,functions,weak,_⟩ := Constructors.methods p
  obtain ⟨fn,method,links,space⟩ := setup_links (n := b.next) functions weak
    (fun j le => boot.free _ le)
  exact ⟨a,b,boot,fn,method,links,alternatives links ordinary rfl (Heap.get_set ..) space⟩

end Checks.Finalization
