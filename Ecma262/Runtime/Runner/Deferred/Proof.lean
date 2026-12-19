module

public import Ecma262.Runtime.Runner.Deferred
public import Ecma262.Runtime.Runner.Series.Source

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open Grammar Grammar.SourceCode Conformance

/-- Each completed host action either reuses the module, stores the
result of a fresh source parse, or delivers a parser or host error. -/
inductive Resolution (δ : Dispatch) (r : Realm) (req : Request)
    (cache : Cache) (h f : Heap) : Cache → Prop where
  | hit (known : cache.lookup req.name = some moduleId)
      (resumed : Runs δ h (finish r req.target (.ok moduleId)) f (.ok ())) :
    Resolution δ r req cache h f cache
  | newModule (absent : cache.lookup req.name = none)
      (offered : req.source = some source)
      (read : Runs δ h (Input.parse r source) parsed (.ok (.ok moduleId)))
      (resumed : Runs δ parsed (finish r req.target (.ok moduleId)) f (.ok ())) :
    Resolution δ r req cache h f ((req.name,moduleId) :: cache)
  | failed (absent : cache.lookup req.name = none)
      (offered : req.source = some source)
      (read : Runs δ h (Input.parse r source) parsed (.ok (.error errors)))
      (resumed : Runs δ parsed (finish r req.target (.error (.object errors.first))) f (.ok ())) :
    Resolution δ r req cache h f cache
  | missing (absent : cache.lookup req.name = none) (unavailable : req.source = none)
      (raise : Runs δ h (thrownValue r (.fault .typeError)) mid (.ok reason))
      (resumed : Runs δ mid (finish r req.target (.error reason)) f (.ok ())) :
    Resolution δ r req cache h f cache

theorem resolve_iff :
    Runs δ h (resolve r cache req) f (.ok updated) ↔ Resolution δ r req cache h f updated := by
  unfold resolve
  constructor
  · intro run
    split at run
    · obtain ⟨_,_,resumed,done⟩ := Series.split run
      cases done
      exact .hit (by assumption) resumed
    · split at run
      case h_2 =>
        obtain ⟨_,reason,make,rest⟩ := Series.split run
        obtain ⟨_,_,resumed,done⟩ := Series.split rest
        cases done
        exact .missing (by assumption) (by cases eq : req.source <;> grind) make resumed
      obtain ⟨_,answer,read,rest⟩ := Series.split run
      cases answer with
      | error errors =>
        obtain ⟨_,_,resumed,done⟩ := Series.split rest
        cases done
        exact .failed (by assumption) (by assumption) read resumed
      | ok moduleId =>
        obtain ⟨_,_,resumed,done⟩ := Series.split rest
        cases done
        exact .newModule (by assumption) (by assumption) read resumed
  · intro step
    cases step with
    | hit known resumed =>
      rw [known]
      exact resumed.bind_normal .done
    | newModule absent offered read resumed | failed absent offered read resumed | missing absent offered read resumed =>
      rw [absent,offered]
      exact read.bind_normal (resumed.bind_normal .done)

/-- Neither payload kind can replace a previously returned identity. -/
theorem Resolution.preserves (step : Resolution δ r req cache h f updated)
    (known : cache.lookup specifier = some moduleId) :
    updated.lookup specifier = some moduleId := by
  cases step with
  | hit | failed | missing => exact known
  | newModule absent =>
    have ne : specifier ≠ req.name := by
      intro same
      subst specifier
      rw [absent] at known
      contradiction
    have mismatch : (specifier == req.name) = false := beq_eq_false_iff_ne.mpr ne
    rw [List.lookup,mismatch]
    exact known

def Located (files : Directory) (req : Request) :=
  files.input req.name = req.source ∧
    (req.source = none → files.absent req.name = true)

theorem picked (queued : pick files h = some req) : Located files req := by
  unfold pick at queued
  split at queued <;> simp [guard] at queued
  all_goals
    split at queued <;> try contradiction
    split at queued <;> try contradiction
    rename_i ok
    cases queued
    refine ⟨rfl, fun empty => ?_⟩
    dsimp only at empty
    rw [empty] at ok
    simpa using ok

/-- The exact source, successful grammar and static checks, and fresh
record that justify each module identity retained in the cache. -/
inductive Origin (δ : Dispatch) (r : Realm) (files : Directory) (name : Address)
    (moduleId : ModuleId) : Prop where
  | js (located : files.input name = some (.js source))
      (parsedSource : Runs δ before (parseSourceModule r source) parsed (.ok (.ok moduleId)))
      (accepted : Accepted .module (sourceFeatures r {}) source.pointsOf tree)
      (compiled : ModuleBody.compile r tree {} = .ok code)
      (fresh : before.modules moduleId = none)
      (stored : parsed.modules moduleId = some (SourceSuccess.record r none tree code)) :
      Origin δ r files name moduleId
  | json (located : files.input name = some (.json source))
      (parsedSource : Runs δ before (parseJSONModule r source) parsed (.ok moduleId)) :
      Origin δ r files name moduleId

def Sourced (δ : Dispatch) (r : Realm) (files : Directory) (cache : Cache) :=
  ∀ name moduleId, cache.lookup name = some moduleId → Origin δ r files name moduleId

theorem Resolution.sourced (step : Resolution δ r req cache h f updated)
    (selected : Located files req) (prior : Sourced δ r files cache) :
    Sourced δ r files updated := by
  cases step with
  | hit | failed | missing => exact prior
  | @newModule source parsed moduleId absent offered read resumed =>
    intro name m known
    rw [List.lookup] at known
    cases same : name == req.name with
    | false =>
      rw [same] at known
      exact prior _ _ known
    | true =>
      rw [same] at known
      cases known
      have eq := eq_of_beq same
      subst name
      cases source with
      | js text =>
        obtain ⟨tree,code,accepted,compiled,fresh,stored⟩ :=
          SourceSuccess.source_module (text := text) (host := none) (opts := {}) read
        exact .js (selected.1.trans offered) read accepted compiled fresh stored
      | json text =>
        exact .json (selected.1.trans offered) (SourceSuccess.reported read)

/-- Recover a resolution history alongside the actual schedule. Every
intermediate cache is sourced and every successful earlier lookup is
preserved when servicing a later request. -/
inductive History (δ : Dispatch) (r : Realm) (files : Directory) :
    Cache → Heap → Heap → Cache → Prop where
  | done (prior : Sourced δ r files cache) (jobs : Waiters.Timers.Service δ r h f)
      (stop : pick files f = none) : History δ r files cache h f cache
  | next (prior : Sourced δ r files cache) (jobs : Waiters.Timers.Service δ r h mid)
      (queued : pick files mid = some req) (selected : Located files req)
      (loaded : Resolution δ r req cache mid after updated)
      (preserved : ∀ name m, cache.lookup name = some m → updated.lookup name = some m)
      (rest : History δ r files updated after f resultCache) : History δ r files cache h f resultCache

theorem history_iff (sourced : Sourced δ r files cache) :
    Schedule δ r files cache h f resultCache ↔ History δ r files cache h f resultCache := by
  constructor
  · intro schedule
    obtain ⟨_,steps⟩ := schedule
    induction steps with
    | done jobs stop => exact .done sourced jobs stop
    | next jobs queued loaded _ ih =>
      have step := resolve_iff.mp loaded
      have located := picked queued
      exact .next sourced jobs queued located step (fun _ _ => step.preserves)
        (ih (step.sourced located sourced))
  · intro history
    induction history with
    | done _ jobs stop => exact ⟨_,.done jobs stop⟩
    | next _ jobs queued selected step _ _ ih =>
      obtain ⟨_,tail⟩ := ih (step.sourced selected sourced)
      exact ⟨_,.next jobs queued (resolve_iff.mpr step) tail⟩

theorem Schedule.history (schedule : Schedule δ r files [] h f resultCache) :
    History δ r files [] h f resultCache := by
  exact (history_iff (by intro _ _ known; contradiction)).mp schedule

theorem Schedule.preserves (path : Schedule δ r files cache h f resultCache)
    (known : cache.lookup name = some m) : resultCache.lookup name = some m := by
  obtain ⟨_,steps⟩ := path
  induction steps with
  | done => exact known
  | next _ _ loaded _ ih => exact ih ((resolve_iff.mp loaded).preserves known)

theorem Schedule.sourced (path : Schedule δ r files cache h f resultCache)
    (prior : Sourced δ r files cache) : Sourced δ r files resultCache := by
  obtain ⟨_,steps⟩ := path
  induction steps with
  | done => exact prior
  | next _ queued loaded _ ih =>
    exact ih ((resolve_iff.mp loaded).sourced (picked queued) prior)

end Ecma262.Runtime.Runner.Deferred
