module

public import Ecma262.Runtime.Runner.Deferred.Proof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Addresses used by this host admit precisely two attribute lists. -/
def query (a : Address) : ModuleRequest :=
  ⟨a.1,if a.2 then [⟨lit "type",lit "json"⟩] else []⟩

theorem equal_iff (a b : Address) :
    moduleRequestsEqual (query a) (query b) = true ↔ a = b := by
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;>
    simp [moduleRequestsEqual,query,Subtype.ext_iff]

theorem json_iff (a : Address) : ModuleLoading.jsonRequest (query a) = a.2 := by
  rcases a with ⟨a,_|_⟩ <;> simp [ModuleLoading.jsonRequest,query]

def Head (h : Heap) (req : Request) : Prop :=
  match req.target with
  | .graph => ∃ g rest, h.loadRequests = g :: rest ∧ g.request = query req.name
  | .dynamic => h.loadRequests = [] ∧
      ∃ d rest, h.dynamicRequests = d :: rest ∧ d.request = query req.name

private theorem exact_query (q : ModuleRequest)
    (allowed : q.attributes = [] ∨ q.attributes = [⟨lit "type",lit "json"⟩]) :
    q = query (q.specifier,q.attributes == [⟨lit "type",lit "json"⟩]) := by
  rcases q with ⟨spec,attrs⟩
  rcases allowed with eq | eq <;> dsimp only at eq <;> subst attrs <;> simp [query]

theorem head (queued : pick files h = some req) : Head h req := by
  unfold pick at queued
  split at queued <;> simp [guard] at queued
  all_goals
    split at queued <;> try contradiction
    split at queued <;> try contradiction
    cases queued
  · exact ⟨_,_,by assumption,exact_query _ (by assumption)⟩
  · exact ⟨by assumption,_,_,by assumption,exact_query _ (by assumption)⟩

theorem Origin.json_source (proven : Origin δ r files address m)
    (json : ModuleLoading.jsonRequest (query address) = true) :
    ∃ text h f, files.json.lookup address.1 = some text ∧
      Runs δ h (parseJSONModule r text) f (.ok m) := by
  rw [json_iff] at json
  cases proven with
  | js located => simp [Directory.input,json] at located
  | json located parsed =>
    simp [Directory.input,json] at located
    exact ⟨_,_,_,located,parsed⟩

/-- A response at a concrete host boundary. The cache records precisely
the normal completions. -/
structure Response where
  target : Target
  address : Address
  result : ModuleCompletion

def Cached (cache : Cache) (a : Address) (res : ModuleCompletion) : Prop :=
  cache.lookup a = res.toOption

theorem Resolution.response (step : Resolution δ r req cache h f updated) :
    ∃ before res, Runs δ before (finish r req.target res) f (.ok ()) ∧
      Cached updated req.name res := by
  cases step with
  | hit known resumed => exact ⟨_,_,resumed,known⟩
  | newModule _ _ _ resumed => exact ⟨_,_,resumed,by simp [Cached,List.lookup,Except.toOption]⟩
  | failed absent _ _ resumed | missing absent _ _ resumed => exact ⟨_,_,resumed,absent⟩

inductive Log (δ : Dispatch) (r : Realm) (files : Directory) :
    Cache → Heap → Heap → Cache → List Response → Prop where
  | done (prior : Sourced δ r files cache) (jobs : Waiters.Timers.Service δ r h f)
      (stop : pick files f = none) : Log δ r files cache h f cache []
  | next (prior : Sourced δ r files cache) (jobs : Waiters.Timers.Service δ r h mid)
      (queued : pick files mid = some req) (front : Head mid req)
      (loaded : Resolution δ r req cache mid after updated)
      (resumed : Runs δ before (finish r req.target res) after (.ok ()))
      (saved : Cached updated req.name res)
      (rest : Log δ r files updated after f last events) :
      Log δ r files cache h f last (⟨req.target,req.name,res⟩ :: events)

theorem recorded :
    History δ r files cache h f last ↔ ∃ events, Log δ r files cache h f last events := by
  constructor
  · intro history
    induction history with
    | done prior jobs stop => exact ⟨_,.done prior jobs stop⟩
    | next prior jobs queued _ loaded _ _ ih =>
      obtain ⟨_,tail⟩ := ih
      obtain ⟨_,_,resumed,saved⟩ := loaded.response
      exact ⟨_,.next prior jobs queued (head queued) loaded resumed saved tail⟩
  · rintro ⟨_,log⟩
    induction log with
    | done prior jobs stop => exact .done prior jobs stop
    | next prior jobs queued _ loaded _ _ _ ih =>
      exact .next prior jobs queued (picked queued) loaded (fun _ _ => loaded.preserves) ih

def Retained (events : List Response) (last : Cache) : Prop :=
  ∀ target a m, Response.mk target a (.ok m) ∈ events → last.lookup a = some m

theorem Log.retained (log : Log δ r files cache h f last events) :
    Retained events last ∧ Sourced δ r files last ∧
    ∀ a m, cache.lookup a = some m → last.lookup a = some m := by
  induction log with
  | done prior _ _ => exact ⟨by simp [Retained],prior,fun _ _ => id⟩
  | next _ _ _ _ loaded _ saved _ ih =>
    obtain ⟨kept,final,extendsCache⟩ := ih
    refine ⟨?_,final,fun _ _ known => extendsCache _ _ (loaded.preserves known)⟩
    intro target a m entry
    rcases List.mem_cons.mp entry with eq | later
    · cases eq
      exact extendsCache _ _ saved
    · exact kept _ _ _ later

theorem Retained.unique (kept : Retained events cache)
    (first : Response.mk t a (.ok m) ∈ events)
    (second : Response.mk u b (.ok n) ∈ events)
    (same : moduleRequestsEqual (query a) (query b) = true) : m = n := by
  cases (equal_iff a b).mp same
  exact Option.some.inj ((kept _ _ _ first).symm.trans (kept _ _ _ second))

theorem Retained.json (kept : Retained events cache) (origin : Sourced δ r files cache)
    (hit : Response.mk t a (.ok m) ∈ events)
    (json : ModuleLoading.jsonRequest (query a) = true) :
    ∃ text h f, files.json.lookup a.1 = some text ∧
      Runs δ h (parseJSONModule r text) f (.ok m) :=
  (origin _ _ (kept _ _ _ hit)).json_source json

/-- The load and evaluation schedules need not be adjacent in the
heap trace. Passing the first cache to the second suffices for identity
even when a dynamic import follows an intervening link and Evaluate. -/
theorem join (first : History δ r files cache h f shared)
    (second : History δ r files shared h' f' last) :
    ∃ left right, Log δ r files cache h f shared left ∧
      Log δ r files shared h' f' last right ∧ Retained (left ++ right) last ∧
      Sourced δ r files last := by
  obtain ⟨_,one⟩ := recorded.mp first
  obtain ⟨_,two⟩ := recorded.mp second
  obtain ⟨kept,sourced,extendsCache⟩ := two.retained
  refine ⟨_,_,one,two,?_,sourced⟩
  intro target a m k
  rcases List.mem_append.mp k with before | after
  · exact extendsCache _ _ (one.retained.1 _ _ _ before)
  · exact kept _ _ _ after

end Ecma262.Runtime.Runner.Deferred
