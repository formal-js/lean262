import Ecma262.Runtime.WeakModel.Residual

namespace Checks.WeakLiveness

open Ecma262 Runtime WeakProcessing WeakModel WeakModel.Query

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

/- A single residual computation on agent 0 has an object A and a
symbol B as weak targets. If the reference to A succeeds, the final
result is Map.get(B). Otherwise a successful dereference of B enables
an observed strict comparison of A against another object. With
both targets masked neither identity is observed. -/
def a := Value.object ⟨0⟩
def b := Value.symbol ⟨1⟩
def other := Value.object ⟨6⟩
def refA : ObjectId := ⟨1⟩
def refB : ObjectId := ⟨2⟩
def table : ObjectId := ⟨3⟩
def registry : ObjectId := ⟨4⟩

def fresh : Heap := {objects := fun _ => none,envs := fun _ => none}
def plain : Cell := {base := Ordinary.create none}
def ref (target : Value) := {plain with weakRefTarget := some (some target)}
def entries : Collections.MapData := [some (b,.boolean true)]
def reg : FinalizationSlots := ⟨{callback := ⟨5⟩},
  [⟨some a,.null,some b⟩,⟨some b,.boolean false,some b⟩]⟩
def shell (cells : List FinalizationCell) : Cell :=
  {plain with finalization := some {reg with cells}}
def before : Heap :=
  let h := ((fresh.addSymbol ⟨1⟩ none).set ⟨5⟩ {plain with callable := true}).set ⟨6⟩ plain
  let refs := ((h.set ⟨0⟩ plain).set refA (ref a)).set refB (ref b)
  (refs.set table {plain with mapStorage := some (.load entries)}).set registry (shell [])
def midway := before.set registry (shell [⟨some a,.null,some b⟩])
def initial := midway.set registry (shell reg.cells)

theorem registrations (δ : Dispatch) :
    Runs δ before (do
      let _ ← finalizationRegister (.object registry) a .null b
      finalizationRegister (.object registry) b (.boolean false) b) initial (.ok .undefined) := by
  have first : Runs δ before (finalizationRegister (.object registry) a .null b)
      midway (.ok .undefined) :=
    .step (.read (c := shell []) rfl) (.step .registry (.step (.write rfl) .done))
  refine first.bind_normal ?_
  exact .step (.read (c := shell [⟨some a,.null,some b⟩]) rfl)
    (.step .registry (.step .registry (.step (.write rfl) .done)))

def world : World := fun i => if i = 0 then initial else fresh

def residual : Residual :=
  .branch (.constant (.object refA))
    (.branch (.constant (.object refB)) .quiet (.equal (.constant a) (.constant other)))
    (.get (.constant (.object table)) (.constant b))

def choice := residual.compile .undefined

variable (δ : Dispatch) (r : Realm)
def site : Site := ⟨.shared,fun _ => δ,0,r⟩
def code := (site δ r).code (some choice)

theorem roots : Covers world [] := by
  intro i u mem
  unfold world at mem
  split at mem <;> contradiction

def branch := fun y : Value => if y = .undefined then Query.quiet else .equal a other
def afterA (h : Heap) := {h with keptAlive := [a]}
def afterB (h : Heap) := {h with keptAlive := [b]}

theorem on_second {xs : Targets} (ans : choice.answer xs initial = some (afterA initial,.ok a)) :
    choice.evaluate xs initial = some (afterA initial,.ok (.boolean true),[b]) := by
  rw [unfold_eval choice ans]
  change evaluate xs (afterA initial) (.get (.object table) b) = _
  rw [unfold_eval _ (f := afterA initial) (out := .ok (.boolean true)) rfl]
  rfl

theorem on_first :
    choice.evaluate [a] initial = some (afterB initial,.ok (.boolean false),[a,other]) := by
  rw [unfold_eval choice (f := initial) (out := .ok .undefined) rfl]
  change evaluate _ initial (.deref (.object refB) branch) = _
  rw [unfold_eval _ (f := afterB initial) (out := .ok b) rfl]
  rfl

theorem on_both : choice.evaluate [a,b] initial = some (initial,.ok .undefined,[]) := by
  rw [unfold_eval choice (f := initial) (out := .ok .undefined) rfl]
  change evaluate _ initial (.deref (.object refB) branch) = _
  rw [unfold_eval _ (f := initial) (out := .ok .undefined) rfl]
  rfl

theorem original (ok : Compatible δ []) : Runs δ initial (choice.program r [])
    {initial with keptAlive := [a]} (.ok (.boolean true)) :=
  (program_iff choice ok).mpr ⟨[b],on_second rfl⟩

theorem ordinary_result (ok : Compatible δ []) : Runs δ initial (residual.ordinary r .undefined)
    {initial with keptAlive := [a]} (.ok (.boolean true)) := by
  rw [←Residual.translated]
  exact original δ r ok

theorem mask_first : Runs (obliviousDispatch δ [a]) initial (choice.program r [a])
    {initial with keptAlive := [b]} (.ok (.boolean false)) :=
  (program_iff choice (oblivious_compatible _ _)).mpr ⟨[a,other],on_first⟩

theorem mask_both : Runs (obliviousDispatch δ [a,b]) initial (choice.program r [a,b]) initial (.ok .undefined) :=
  (program_iff choice (oblivious_compatible _ _)).mpr ⟨[],on_both⟩

theorem delivered : ∃ t, Hypothetical (code δ r) world [a] t ∧
    Delivered (site δ r) t {initial with keptAlive := [b]} (.ok (.boolean false)) [a,other] :=
  produce (q := choice) (s := site δ r) (w := world) (xs := [a]) on_first

theorem both_singletons :
    Live (code δ r) world [a] ∧ Live (code δ r) world [b] :=
  by
    constructor
    · apply live_iff.mpr
      right
      unfold seenAny
      change Option.any _ (choice.evaluate [a] initial) = true
      rw [on_first]; rfl
    · apply live_iff.mpr
      right
      unfold seenAny
      change Option.any _ (choice.evaluate [b] initial) = true
      rw [on_second rfl]; rfl

theorem together : ¬Live (code δ r) world [a,b] := by
  intro live
  rcases live_iff.mp live with ⟨i,u,_,held⟩|seen
  · exact List.not_mem_nil (roots i u held)
  · unfold seenAny at seen
    change Option.any _ (choice.evaluate [a,b] initial) = true at seen
    rw [on_both] at seen
    exact Bool.false_ne_true seen

theorem collectible :
    (∃ s : Sweep (code δ r) world, a ∈ s.targets) ∧
    (∃ s : Sweep (code δ r) world, b ∈ s.targets) :=
  by
    constructor <;> apply (collectible_iff roots).mp <;>
      simp only [individual,relevant,site,seenAny,kept] <;> decide +kernel

/-- A request to schedule cleanup is optional even when several
matching registrations are cleared together. Tokens remain unchanged. -/
def sweep : Sweep (code δ r) world where
  targets := [a,b]
  distinct := by decide
  allowed := by
    intro v mem
    simp at mem
    rcases mem with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  dead := together δ r
  requests := fun _ => []
  registrations := by simp [eligible]

theorem atomic :
    let result := (sweep δ r).clear (sweep δ r).requests
    Collect (asValidFuture (code δ r)) world result ∧
    (result 0).objects refA = some {plain with weakRefTarget := some none} ∧
    (result 0).objects refB = some {plain with weakRefTarget := some none} ∧
    ∃ c slots, (result 0).objects registry = some c ∧
      c.finalization = some slots ∧ slots.cells =
        [⟨none,.null,some b⟩,⟨none,.boolean false,some b⟩] ∧
      (result 0).cleanupJobs = [] := by
  refine ⟨(sweep δ r).shared_step rfl _ (by simp) (by simp [sweep]),rfl,rfl,?_⟩
  exact ⟨_,_,rfl,rfl,rfl,rfl⟩

/-- Replacing the conditional probe with a directly observed Map.get
protects B in *both* the WeakRef and registry, even though no agent
has kept it. The same fact holds on a lookup miss. -/
theorem protect_key (key : Value) :
    IndividuallyLive ((site δ r).code (some (.get (.object table) key))) world key :=
  map_key (s := site δ r) (w := world) key (c := {plain with mapStorage := some (.load entries)})
    (entries := entries) rfl rfl

theorem protected_by_code :
    let expression := Residual.get (.constant (.object table)) (.constant b)
    ∀ s : Sweep ((site δ r).code (some (expression.compile .undefined))) world,
      targetOf (s.clear s.requests 0) (registry,1) = some b := by
  intro expression
  apply (Residual.registration (s := site δ r) (p := expression) roots
    (a := 0) (o := registry) (c := {plain with finalization := some reg})
    (reg := reg) (i := 1) (cell := ⟨some b,.boolean false,some b⟩)
    (v := b) rfl rfl rfl rfl).mp
  simp only [individual,relevant,site,seenAny,kept,expression]
  rfl

theorem survives (s : Sweep ((site δ r).code (some (.get (.object table) b))) world) :
    let after := s.clear s.requests 0
    (∃ c, after.objects refB = some c ∧ c.weakRefTarget = some (some b)) ∧
    targetOf after (registry,1) = some b ∧ (registry,1) ∉ s.requests 0 := by
  have live := protect_key δ r b
  refine ⟨(ref_iff (w := world) (a := 0) (c := ref b) (o := refB) (v := b) rfl rfl).mp
    live s,?_,fun job => s.request_not_live (v := b) job rfl live⟩
  exact (registration_iff (w := world) (a := 0) (o := registry) (v := b)
    (i := 1) (c := {plain with finalization := some reg}) (reg := reg)
    (cell := ⟨some b,.boolean false,some b⟩) rfl rfl rfl rfl).mp live s

theorem stale_receiver :
    let bad := Query.get (.object refA) b
    Runs δ initial (bad.program r [b]) initial (.error (.fault .typeError)) ∧
    ¬Live ((site δ r).code (some bad)) world [b] := by
  refine ⟨?_,?_⟩
  · exact (get_iff (δ := δ) (r := r) (recv := .object refA) (key := b)).mpr rfl
  · intro live
    rcases live_iff.mp live with ⟨i,u,_,held⟩|seen
    · exact List.not_mem_nil (roots i u held)
    · have miss : seenAny (site δ r) world (.get (.object refA) b) [b] = false := by
        simp only [seenAny,site]
        decide +kernel
      exact Bool.false_ne_true (miss.symm.trans seen)

theorem other_agent_keeps :
    let keptByOne : World := fun i => if i = 1 then {fresh with keptAlive := [a]} else world i
    IndividuallyLive (code δ r) keptByOne a := by
  intro w
  have allAgents : Covers w [1] := by
    intro i v held
    unfold w at held
    split at held
    · simp_all
    · exact False.elim (List.not_mem_nil (roots i v held))
  apply (individual_iff (s := site δ r) (q := choice) allAgents).mp
  simp only [individual,relevant,site,seenAny,kept,w]
  decide +kernel

end Checks.WeakLiveness
