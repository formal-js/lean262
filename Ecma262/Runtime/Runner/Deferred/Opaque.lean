module

public import Ecma262.Runtime.Runner.Deferred.Contract

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred.Opaque
open JSONModuleQueue
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {δ : Dispatch} {r : Realm} {h f : Heap} {result : ParseResult ModuleId}

/-- A request's graph state or Promise capability must be opaque to
HostLoadImportedModule. Even replacing the complete queues and both
issue histories cannot affect an input parse or the fresh ids it uses. -/
theorem parse (defs : Definitions δ) {source : Input}
    (read : Runs δ h (source.parse r) f (.ok result)) :
    Replay δ h (source.parse r) f (.ok result) := by
  intro donor
  cases source with
  | js source =>
    cases result with
    | ok m =>
      obtain ⟨_,_,good,compiled,fresh,rfl⟩ := SourceModuleQueue.success_iff.mp read
      exact SourceModuleQueue.success_iff.mpr ⟨_,_,good,compiled,fresh,rfl⟩
    | error errors =>
      obtain ⟨⟨fresh,rfl,one⟩,err⟩ := SourceModuleQueue.failure_iff.mp read
      exact SourceModuleQueue.failure_iff.mpr ⟨⟨fresh,rfl,one⟩,err⟩
  | json source =>
    cases result with
    | error errors =>
      obtain ⟨bad,fresh,rfl,one⟩ := (rejected_iff defs).mp read
      exact (rejected_iff defs).mpr ⟨bad,fresh,rfl,one⟩
    | ok m =>
      obtain ⟨node,t,before,v,d,work,_,fresh,rfl⟩ := (accepted_iff defs).mp read
      have replay := (JSONModuleQueue.evaluate defs d work).2.2 donor
      exact (accepted_iff defs).mpr ⟨_,_,_,_,d,replay,(JSONModuleQueue.evaluate defs d replay).1,fresh,rfl⟩

variable {cache updated : Cache} {req : Request} {res : ModuleCompletion}

/-- The point immediately before FinishLoadingImportedModule. Neither
the payload nor its discriminant is an argument to the decision. -/
inductive Decision (δ : Dispatch) (r : Realm) (name : Address) (source : Option Input)
    (cache : Cache) (h : Heap) : Heap → ModuleCompletion → Cache → Prop where
  | hit (known : cache.lookup name = some m) : Decision δ r name source cache h h (.ok m) cache
  | fresh (miss : cache.lookup name = none) (offered : source = some input)
      (read : Runs δ h (Input.parse r input) mid (.ok (.ok m))) :
      Decision δ r name source cache h mid (.ok m) ((name,m) :: cache)
  | failed (miss : cache.lookup name = none) (offered : source = some input)
      (read : Runs δ h (Input.parse r input) mid (.ok (.error errors))) :
      Decision δ r name source cache h mid (.error (.object errors.first)) cache
  | missing (miss : cache.lookup name = none) (absent : source = none)
      (raised : Runs δ h (thrownValue r (.fault .typeError)) mid (.ok e)) :
      Decision δ r name source cache h mid (.error e) cache

theorem resolve :
    Runs δ h (Deferred.resolve r cache req) f (.ok updated) ↔
      ∃ mid res, Decision δ r req.name req.source cache h mid res updated ∧
        Runs δ mid (finish r req.target res) f (.ok ()) := by
  rw [resolve_iff]
  constructor
  · intro path
    cases path with
    | hit known resumed => exact ⟨_,_,.hit known,resumed⟩
    | newModule miss offered read resumed => exact ⟨_,_,.fresh miss offered read,resumed⟩
    | failed miss offered read resumed => exact ⟨_,_,.failed miss offered read,resumed⟩
    | missing miss absent raised resumed => exact ⟨_,_,.missing miss absent raised,resumed⟩
  · rintro ⟨_,_,path,resumed⟩
    cases path with
    | hit known => exact .hit known resumed
    | fresh miss offered read => exact .newModule miss offered read resumed
    | failed miss offered read => exact .failed miss offered read resumed
    | missing miss absent raised => exact .missing miss absent raised resumed

theorem Decision.redirected (defs : Definitions δ)
    (path : Decision δ r name source cache h f res updated) (donor : Heap) :
    Decision δ r name source cache (redirect h donor) (redirect f donor) res updated := by
  cases path with
  | hit known => exact .hit known
  | fresh miss offered read => exact .fresh miss offered (parse defs read donor)
  | failed miss offered read => exact .failed miss offered (parse defs read donor)
  | missing miss absent raised =>
    refine .missing miss absent ?_
    obtain ⟨_,_,alloc,tail⟩ := Series.split raised
    cases tail
    obtain ⟨o,free,rfl,eq⟩ := ArrayInstances.alloc_iff.mp alloc
    cases eq
    exact Runs.bind_normal (ArrayInstances.alloc_iff.mpr ⟨_,free,rfl,rfl⟩) .done

/-- The host selects on a projection that omits referrers, graph
state, host data and the capability triple. -/
def front (h : Heap) : Option (Target × Grammar.ModuleRequest) :=
  match h.loadRequests, h.dynamicRequests with
  | g :: _, _ => some (.graph,g.request)
  | [], d :: _ => some (.dynamic,d.request)
  | [], [] => none

theorem pick_same (files : Directory) (same : front h = front f) :
    pick files h = pick files f := by
  cases hg : h.loadRequests <;> cases hd : h.dynamicRequests <;>
    cases fg : f.loadRequests <;> cases fd : f.dynamicRequests <;>
    simp [front,hg,hd,fg,fd] at same <;> simp only [pick,hg,hd,fg,fd,same]

/-- Separate the resolution from the continuation of each host call.
Any substitute payloads with the same visible request admit the same
decision, including allocation of the same error object. A continuation
must resume the substituted payload and may behave differently. -/
theorem opaque_payloads (defs : Definitions δ) (selected : pick files h = some req)
    (completed : Runs δ h (Deferred.resolve r cache req) f (.ok updated)) :
    ∃ mid res, Decision δ r req.name req.source cache h mid res updated ∧
      Runs δ mid (finish r req.target res) f (.ok ()) ∧
      ∀ donor, front donor = front h →
        pick files (redirect h donor) = some req ∧
        Decision δ r req.name req.source cache (redirect h donor) (redirect mid donor) res updated ∧
        ∀ after, Runs δ (redirect mid donor) (finish r req.target res) after (.ok ()) →
          Runs δ (redirect h donor) (Deferred.resolve r cache req) after (.ok updated) := by
  obtain ⟨mid,res,choice,continued⟩ := resolve.mp completed
  refine ⟨mid,res,choice,continued,fun donor same => ?_⟩
  have sameChoice := choice.redirected defs donor
  exact ⟨(pick_same files (h := redirect h donor) same).trans selected,sameChoice,
    fun _ next => resolve.mpr ⟨_,_,sameChoice,next⟩⟩

end Ecma262.Runtime.Runner.Deferred.Opaque
