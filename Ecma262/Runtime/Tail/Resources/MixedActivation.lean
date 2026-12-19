module

public import Ecma262.Runtime.Tail.Resources.MixedSpace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {h f : Heap} {δ : Dispatch} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn obj it : ObjectId} {id : EnvId}
  {recv : Value} {s : FunctionSlots} {out : Outcome Unit}
local notation "machine" => ecmaDispatch initial opts host policy

private def Top (h f : Heap) : {β : Type} → Command β → Outcome β → Prop
  | _, .replaceTop ctx, out => f = {h with contexts := ctx :: h.contexts.tail} ∧ out = .ok ()
  | _, _, _ => True

private theorem replaced {cmd : Command α} {ans : Outcome α} (step : Executes δ h cmd f ans) :
    Top h f cmd ans := by
  cases step <;> first | trivial | exact ⟨rfl,rfl⟩

private def parameterStep (r : Realm) (id : EnvId) : Program Unit := do
  bindParameters r [] [] id false true
  setLexicalEnvironment (some id)
  return ()

private theorem only_iterator
    (run : Runs δ (argumentHeap h r fn s id recv obj) (parameterStep r id) f out) :
    ∃ it, (withArgs h r obj).objects it = none ∧ h.generators it = none ∧
      f = ready h r fn s id recv obj it ∧ out = .ok () := by
  cases run;rename_i x next
  obtain ⟨it,free,eq,ok⟩ := ArrayInstances.alloc_iff.mp (.step x .done)
  cases eq;cases ok
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
  cases next;rename_i x next;obtain ⟨_,eq,rfl,rfl⟩ := EnvironmentRecords.evidence x
  cases eq
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := HostLayer.startup x
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := HostLayer.startup x
  cases next;rename_i fresh next
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := HostLayer.startup x
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence x
  cases next;rename_i x next;obtain ⟨rfl,rfl⟩ := replaced x
  cases next
  exact ⟨it,free,fresh,rfl,rfl⟩

private theorem sequence (r : Realm) :
    populate r = (do
      let id ← required (← currentContext).lexical
      let obj ← createUnmappedArgumentsObject r []
      (do
        createBinding id (lit "arguments") argKind
        initializeBinding id (lit "arguments") (.object obj))
      parameterStep r id) := by
  simp only [populate,parameterStep,Bind.bind,Program.bind_assoc]

theorem populate_iff :
    Runs machine (boundHeap h r fn s id recv) (populate r) f out ↔
      ∃ obj it, h.objects obj = none ∧ (withArgs h r obj).objects it = none ∧
        h.generators it = none ∧ f = ready h r fn s id recv obj it ∧ out = .ok () := by
  constructor
  · rw [sequence]
    simp only [Bind.bind,EnvironmentRecords.context_iff]
    rintro ⟨ctx,top,run⟩
    change some (context r fn s id) = some ctx at top
    cases top
    obtain ⟨i,ei,next⟩ := EnvironmentRecords.required_iff.mp run
    change some id = some i at ei
    cases ei
    obtain ⟨m,res,alloc,more⟩ := Conventions.steps_iff.mp next
    obtain ⟨obj,free,rfl,rfl⟩ := unmapped.mp alloc
    obtain ⟨u,res,store,finish⟩ := Conventions.steps_iff.mp more
    obtain ⟨rfl,rfl⟩ := (names h r fn s id recv obj _ _).mp store
    obtain ⟨it,fresh,gen,eq,ok⟩ := (only_iterator (h := h) (r := r) (fn := fn)
      (s := s) (id := id) (recv := recv) (obj := obj) finish)
    exact ⟨obj,it,free,fresh,gen,eq,ok⟩
  · rintro ⟨obj,it,free,fresh,gen,rfl,rfl⟩
    exact populate_run free fresh gen

end Ecma262.Runtime.Tail.Resources.Mixed
