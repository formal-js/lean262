module

public import Ecma262.Runtime.Finalization.Reentry

@[expose] public section

namespace Ecma262.Runtime.Finalization.Reentry
open WeakConstructors (Entry enter unregister_iff)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h f : Heap} {o invokeFn unregister cb held : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {err : ObjectId}

def typeError (r : Realm) := errorCell (r.errorProto (.native .typeError))

/-- Reversing the selection order invokes null. Function.prototype.call
throws a fresh TypeError in its own realm, leaving the other cell intact. -/
theorem invoke_null (links : Links r h o invokeFn unregister cb held)
    (fresh : h.objects err = none) :
    Runs dispatch h (hostCallJobCallback false {callback := cb} .undefined [.null])
      (h.set err (typeError r)) (.error (.thrown (.object err))) := by
  obtain ⟨_,seen,_,_,enabled,_⟩ := links.method.live
  let outer := enter h r invokeFn
  let inner := enter outer r invokeFn
  have fail : Runs dispatch inner (functionCall .null .undefined []) inner
      (.error (.fault .typeError)) := .done
  have exposed := fail.expose_fault r (o := err) fresh
  have called : Runs dispatch outer (call (.object invokeFn) .null [])
      (outer.set err (typeError r)) (.error (.thrown (.object err))) := by
    apply (links.method.after (final := outer) rfl).call_iff.mpr
    exact withContext_restores _ outer _ _ _ _ exposed
  apply through_bound (args := [.null]) links.callback _ .undefined
  apply links.method.call_iff.mpr
  apply withContext_restores _ h (outer.set err (typeError r)) _ _ _
  apply Runs.expose_thrown
  change Runs _ outer (functionCall (.object invokeFn) .null []) _ _
  refine .step (.read seen) ?_
  simp only [Program.bind,enabled]
  exact .step .contexts (.step .replaceContexts called)

def failed (h : Heap) (r : Realm) (o cb held err : ObjectId) : Heap :=
  (h.set o (registry r cb [first held])).set err (typeError r)

theorem reversed (links : Links r h o invokeFn unregister cb held)
    (ordinary : r.browser = false)
    (found : h.objects o = some (registry r cb [first held,second o]))
    (fresh : h.objects err = none) :
    let last := failed h r o cb held err
    let thrown := Abrupt.thrown (.object err)
    Cleanup dispatch o h [⟨h,last,.error thrown⟩] last (.error thrown) ∧
    Runs dispatch h (finalizationJob o) (report last (.object err)) (.ok ()) ∧
    last.objects o = some (registry r cb [first held]) ∧
    last.objects err = some (typeError r) ∧
    (report last (.object err)).cleanupErrors = h.cleanupErrors ++ [.object err] := by
  intro last thrown
  have ne : o ≠ err := by rintro rfl; rw [found] at fresh; contradiction
  have visit : Call dispatch o false {callback := cb} h last (.error thrown) := by
    let slots : FinalizationSlots := ⟨{callback := cb},[first held,second o]⟩
    refine ⟨_,slots,1,second o,⟨found,rfl,rfl,rfl⟩,?_⟩
    have space : (h.set o (registry r cb [first held])).objects err = none := by
      rw [Heap.get_other _ _ _ _ ne.symm,fresh]
    exact invoke_null (links.after found rfl (registry r cb [first held])) space
  have walk : Cleanup dispatch o h [⟨h,last,.error thrown⟩] last (.error thrown) := by
    refine ⟨_,⟨{callback := cb},[first held,second o]⟩,found,rfl,?_⟩
    change Visits _ _ r.browser _ _ _ _ _
    rw [ordinary]
    exact .abrupt visit
  exact ⟨walk,job_iff.mpr ⟨_,r,_,_,_,found,rfl,walk,rfl,rfl⟩,
    (Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),Heap.get_set ..,rfl⟩

theorem skipped (found : h.objects o = some (registry r cb [first held,second o])) :
    Runs dispatch h (finalizationJob o) h (.ok ()) := by
  let slots : FinalizationSlots := ⟨{callback := cb},[first held,second o]⟩
  exact job_iff.mpr ⟨_,r,[],h,.ok (),found,rfl,⟨_,slots,found,rfl,.stop ⟨_,slots,found,rfl⟩⟩,rfl,rfl⟩

end Ecma262.Runtime.Finalization.Reentry
