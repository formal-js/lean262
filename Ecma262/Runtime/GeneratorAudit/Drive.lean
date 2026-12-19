module

public import Ecma262.Runtime.ArrayIteration.Products
public import Ecma262.Runtime.GeneratorFunctionsInheritance

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {op : GeneratorMethod} {v recv : Value}
    {h f : Heap} {g : ObjectId} {c : Cell} {s : GeneratorSlots}
    {brand : Option JSString} {input out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The final state update must retain the *current* ordinary properties,
including changes made while the generator was executing. -/
def changed (c : Cell) (s : GeneratorSlots) (state : GeneratorState) : Cell :=
  {c with generatorSlots := some {s with state}}

def put (g : ObjectId) (state : GeneratorState) : Effect Unit := fun h f out =>
  ∃ c s, h.objects g = some c ∧ c.generatorSlots = some s ∧
    f = h.set g (changed c s state) ∧ out = .ok ()

theorem state (g : ObjectId) (state : GeneratorState) :
    run δ (setGeneratorState g state) = put g state := by
  funext h f out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step read rest =>
      obtain ⟨c,live,rfl,rfl⟩ := EnvironmentRecords.evidence read
      obtain ⟨s,found,write⟩ := EnvironmentRecords.required_iff.mp rest
      change run δ (Runtime.write g (changed c s state)) _ _ _ at write
      rw [run_write] at write
      exact ⟨c,s,live,found,write.2⟩
  · rintro ⟨c,s,live,found,rfl,rfl⟩
    refine .step (.read live) ?_
    exact EnvironmentRecords.required_iff.mpr ⟨s,found,.step (.write live) .done⟩

theorem put_at (live : h.objects g = some c) (found : c.generatorSlots = some s)
    {after : Unit → Effect α} {o : Outcome α} {state : GeneratorState} :
    followed (put g state) after h f o ↔ after () (h.set g (changed c s state)) f o := by
  simp [followed,put,live,found]
  exact ⟨fun ⟨_,go⟩ => go, fun go => ⟨(),go⟩⟩

def discard (g : ObjectId) : Effect Unit := fun h f out =>
  f = h.storeFrame g none ∧ out = .ok ()

/-- Only the saved continuation is entered, exactly once. Suspension
captures the context at the yield site, not the original context. In
both alternatives the invoking stack is reinstated. -/
def drive (δ : Dispatch) (g : ObjectId) (input : Outcome Value) : Effect GeneratorResult :=
  fun h f out => ∃ frame mid, h.generators g = some frame ∧
    let start := h.beginGenerator g frame.context
    let body := frame.resume input
    ((∃ result, Runs δ start body mid (.ok result) ∧
      f = {mid with contexts := h.contexts} ∧ out = .ok (.finish result)) ∨
    (∃ ctx point resume, Suspends δ start body mid point resume ∧ mid.contexts = ctx :: h.contexts ∧
      f = mid.pauseGenerator g h.contexts ⟨ctx,resume⟩ point ∧ out = .ok (.paused point)))

private def CommandEffect (δ : Dispatch) : {α : Type} → Command α → Effect α
  | _, .discardGenerator g => discard g
  | _, .driveGenerator g input => drive δ g input
  | _, _ => fun _ _ _ => True

private theorem evidence {cmd : Command α} {o : Outcome α} (step : Executes δ h cmd f o) :
    CommandEffect δ cmd h f o := by
  cases step <;> try exact True.intro
  case discardGenerator => exact ⟨rfl,rfl⟩
  case generatorFinish found term => exact ⟨_,_,found,.inl ⟨_,term,rfl,rfl⟩⟩
  case generatorPause found pause stack => exact ⟨_,_,found,.inr ⟨_,_,_,pause,stack,rfl,rfl⟩⟩

theorem release (g : ObjectId) : run δ (Program.issue (.discardGenerator g)) = discard g := by
  funext h f out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact evidence cmd
  · rintro ⟨rfl,rfl⟩; exact .step .discardGenerator .done

theorem resume (g : ObjectId) (input : Outcome Value) :
    run δ (Program.issue (.driveGenerator g input)) = drive δ g input := by
  funext h f out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact evidence cmd
  · rintro ⟨_,_,found,⟨_,term,rfl,rfl⟩|⟨_,_,_,pause,stack,rfl,rfl⟩⟩
    · exact .step (.generatorFinish found term) .done
    · exact .step (.generatorPause found pause stack) .done

end Ecma262.Runtime.GeneratorAudit
