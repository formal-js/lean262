module

public import Ecma262.Runtime.Runner.Deferred.Identity

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {files : Directory} {h f : Heap} {req : Request}
    {δ : Dispatch} {r : Realm} {cache updated : Cache} {a : Address}

/-- A supported address at the front of either queue is serviced precisely
when it has an offered input or the host can decide its absence. -/
theorem selected_iff : pick files h = some req ↔ Head h req ∧ Located files req := by
  refine ⟨fun queued => ⟨head queued,picked queued⟩,?_⟩
  rintro ⟨front,source,absent⟩
  rcases req with ⟨target,⟨s,isJson⟩,input⟩
  have enabled : (files.input (s,isJson)).isSome || files.absent (s,isJson) := by
    dsimp only at source absent
    rw [source]
    cases input
    · exact absent rfl
    · rfl
  dsimp only at source
  subst input
  cases target with
  | graph =>
    obtain ⟨g,rest,gs,request⟩ := front
    cases isJson <;> simp [pick,gs,request,query,guard] at enabled ⊢ <;> simp [enabled]
  | dynamic =>
    obtain ⟨empty,d,rest,ds,request⟩ := front
    cases isJson <;> simp [pick,empty,ds,request,query,guard] at enabled ⊢ <;> simp [enabled]

/-- Presence takes precedence, including when a host explicitly supplies
a bare name. No source is manufactured for unavailable inputs. -/
theorem source_selected (front : Head h ⟨target,a,some src⟩)
    (located : files.input a = some src) : pick files h = some ⟨target,a,some src⟩ :=
  selected_iff.mpr ⟨front,located,by intro bad; contradiction⟩

theorem missing_selected (front : Head h ⟨target,a,none⟩)
    (miss : files.input a = none)
    (simple : ∀ u ∈ a.1.val, u.val ≠ 47 ∧ u.val ≠ 92 ∧ u.val ≠ 58) :
    pick files h = some ⟨target,a,none⟩ := by
  refine selected_iff.mpr ⟨front,miss,fun _ => ?_⟩
  have clean : a.1.val.all (fun u => u.val != 47 && u.val != 92 && u.val != 58) := by
    apply List.all_eq_true.mpr
    intro u mem
    obtain ⟨x,y,z⟩ := simple u mem
    simp [x,y,z]
  cases e : a.1.val.isEmpty <;> simp [Directory.absent,bare,e,clean]

theorem cache_missing (prior : Sourced δ r files cache)
    (missing : files.input a = none) : cache.lookup a = none := by
  cases stored : cache.lookup a with
  | none => rfl
  | some id =>
    cases prior a id stored with
    | js loc | json loc => rw [missing] at loc; contradiction

/-- A completed response for an unavailable input delivers the materialized
TypeError to FinishLoadingImportedModule and keeps the cache unchanged. -/
theorem missing_finished (prior : Sourced δ r files cache)
    (queued : pick files h = some req) (missing : files.input req.name = none)
    (ran : Runs δ h (resolve r cache req) f (.ok updated)) :
    updated = cache ∧ ∃ mid reason,
      Runs δ h (thrownValue r (.fault .typeError)) mid (.ok reason) ∧
      Runs δ mid (finish r req.target (.error reason)) f (.ok ()) := by
  have noId := cache_missing prior missing
  have noSource := (picked queued).1.symm.trans missing
  cases resolve_iff.mp ran with
  | hit known => rw [noId] at known; contradiction
  | failed _ offered | newModule _ offered => rw [noSource] at offered; contradiction
  | missing _ _ raise resume => exact ⟨rfl,_,_,raise,resume⟩

end Ecma262.Runtime.Runner.Deferred
