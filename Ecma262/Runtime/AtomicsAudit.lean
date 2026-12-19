module

public import Ecma262.Runtime.AtomicsAudit.Edge
public import Ecma262.Runtime.AtomicsAudit.Memory

@[expose] public section

namespace Ecma262.Runtime.AtomicsAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
open Memory.Waiters (Deadline)
open AtomicWait (Mode Destination)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {v : Value} {k : Memory.Waiters.Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory

theorem Installed.after (installed : Installed r h)
    (unchanged : ∀ o, h.objects o ≠ none → final.objects o = h.objects o) : Installed r final := by
  have prop {i k value} (found : own h i k = some value) : own final i k = some value := by
    unfold own at *
    rw [unchanged i (by intro no; rw [no] at found; contradiction)]
    exact found
  refine ⟨prop installed.global,prop installed.tag,?_,?_⟩
  · obtain ⟨c,seen,rest⟩ := installed.ordinary
    exact ⟨c,(unchanged _ (by simp [seen])).trans seen,rest⟩
  · intro op
    obtain ⟨fn,desc,entry⟩ := installed.methods op
    obtain ⟨_,atFn,_⟩ := entry.live
    exact ⟨fn,prop desc,entry.after (unchanged fn (by simp [atFn]))⟩

theorem Installed.fresh {o : ObjectId} (installed : Installed r h) (space : h.objects o = none)
    (obj : Cell) : Installed r (h.set o obj) :=
  installed.after (fun i live => Heap.get_other h o i obj (by rintro rfl; exact live space))

/-- The actual successful return object records exactly the result of the
comparison and the immediate timeout test. All ordinary data attributes on
both properties are true. -/
theorem Installed.async_fields (installed : Installed r h)
    (run : Runs dispatch h (publicCall r .waitAsync args) final (.ok v)) :
    ∃ f mid k cap o t e seen,
      Witness dispatch r args .«async» (enter h r f) mid k (.promise cap o) t e seen ∧
      v = .object o ∧
      let fastPath := fast (AtomicWait.realTimeout t) e seen
      let returnedValue := fastPath.getD (.object cap.promise)
      final.objects o = some (pair r fastPath.isNone returnedValue) ∧
      own final o (key "async") = some ⟨.data (.boolean fastPath.isNone) true,true,true⟩ ∧
      own final o (key "value") = some ⟨.data returnedValue true,true,true⟩ := by
  obtain ⟨_,link⟩ := installed.methods .waitAsync
  obtain ⟨stop,_,_,cap,o,t,e,seen,wtn,result,rfl,rfl⟩ := (installed.waitAsync_iff link).mp run
  refine ⟨_,_,_,cap,o,t,e,seen,wtn,rfl,?_⟩
  let path := fast (AtomicWait.realTimeout t) e seen
  have found : stop.objects o = some (pair r path.isNone (path.getD (.object cap.promise))) := by
    unfold AsyncResult at result
    unfold path
    split at result
    · rename_i x eq
      obtain ⟨_,_,rfl⟩ := result
      rw [eq]
      exact Heap.get_set ..
    · rename_i eq
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := result
      rw [eq]
      exact Heap.get_set ..
  refine ⟨found,?_⟩
  simp only [own,found,Option.bind_some]
  exact fields ..

/-- A successful call on this stream cannot have taken the matched
one-tick branch before the first sample. A mismatch remains possible. -/
theorem Installed.async_clock (installed : Installed r h)
    (run : Runs (ecmaDispatch initial opts fastClock policy) h (publicCall r .waitAsync args)
      final (.ok v)) :
    ∃ f mid k cap o t e seen,
      Witness (ecmaDispatch initial opts fastClock policy) r args .«async»
        (enter h r f) mid k (.promise cap o) t e seen ∧
      v = .object o ∧ (mid.timeReads = 0 → t = oneTick → e ≠ seen) := by
  obtain ⟨_,link⟩ := installed.methods .waitAsync
  obtain ⟨_,_,_,_,_,_,_,_,wtn,result,ret,_⟩ := (installed.waitAsync_iff link).mp run
  refine ⟨_,_,_,_,_,_,_,_,wtn,ret,?_⟩
  rintro origin rfl rfl
  exact deadline_gap origin _ result

end Ecma262.Runtime.AtomicsAudit
