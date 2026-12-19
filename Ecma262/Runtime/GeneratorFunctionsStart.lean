module

public import Ecma262.Runtime.GeneratorFunctionsInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorFunctions
open SourceSuccess (bind_ok)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {g fn parent : ObjectId}
    {mode : Bool} {ctx : ExecutionContext} {stmt : Statement} {init : Program Unit}

def frame (ctx : ExecutionContext) (g : ObjectId) (stmt : Statement) : GeneratorFrame :=
  ⟨{ctx with generator := some g},fun _ => stmt⟩

def parked (h : Heap) (g : ObjectId) (ctx : ExecutionContext) (rest : ContextStack)
    (stmt : Statement) : Heap :=
  let saved := frame ctx g stmt
  {h.storeFrame g (some saved) with contexts := saved.context :: rest}

private def replaced (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .replaceContexts stack, out => f = {h with contexts := stack} ∧ out = .ok ()
  | _, _, _ => True

private theorem stack {cmd : Command α} (step : Executes δ h cmd f out) :
    replaced h f cmd out := by
  cases step <;> try exact True.intro
  exact ⟨rfl,rfl⟩

theorem start_iff :
    Runs δ h (generatorStart g stmt) f out ↔
      ∃ ctx rest, h.contexts = ctx :: rest ∧ h.generators g = none ∧
        f = parked h g ctx rest stmt ∧ out = .ok () := by
  constructor
  · intro run
    cases run with
    | step read next =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence read
      rename_i h
      dsimp only [Program.bind] at next
      cases eq : h.contexts with
      | nil =>
        rw [eq] at next
        change Runs δ h (Program.issue (.resolve none)) f out at next
        obtain ⟨_,bad,_⟩ := EnvironmentRecords.issued next
        contradiction
      | cons ctx rest =>
        rw [eq] at next
        cases next with
        | step write save =>
          obtain ⟨rfl,rfl⟩ := stack write
          cases save with
          | saveGenerator fresh done =>
            cases done
            exact ⟨ctx,rest,rfl,fresh,rfl,rfl⟩
  · rintro ⟨ctx,rest,top,free,rfl,rfl⟩
    refine .step .contexts ?_
    dsimp only [Program.bind]
    rw [top]
    exact .step .replaceContexts (.saveGenerator free .done)

def initial (mode : Bool) (parent : ObjectId) : Cell :=
  {base := Ordinary.create (some parent),generatorSlots := some {asynchronous := mode}}

/-- Retain the extra empty-queue write of AsyncGeneratorStart. -/
def staged (h : Heap) (mode : Bool) (g parent : ObjectId) : Heap :=
  let first := h.set g (initial mode parent)
  if mode then first.set g (initial mode parent) else first

theorem staged_get (h : Heap) (mode : Bool) (g parent : ObjectId) :
    (staged h mode g parent).objects g = some (initial mode parent) ∧
    (staged h mode g parent).contexts = h.contexts ∧
    (staged h mode g parent).generators = h.generators := by
  cases mode <;> exact ⟨Heap.get_set ..,rfl,rfl⟩

private theorem reset (live : h.objects g = some (initial true parent)) :
    Runs δ h (updateGenerator g fun s => {s with queue := []}) f out ↔
    f = h.set g (initial true parent) ∧ out = .ok () := by
  constructor
  · intro ran
    cases ran with
    | step read rest =>
      obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence read
      cases live.symm.trans found
      obtain ⟨_,slots,write⟩ := EnvironmentRecords.required_iff.mp rest
      cases slots
      change ReferenceRecords.run δ (Runtime.write g (initial true parent)) _ _ _ at write
      rw [ReferenceRecords.run_write] at write
      exact write.2
  · rintro ⟨rfl,rfl⟩
    exact .step (.read live) (.step .resolve (.step (.write live) .done))

private theorem start_both :
    Runs δ (h.set g (initial mode parent))
      (if mode then asyncGeneratorStart g stmt else generatorStart g stmt) f out ↔
    Runs δ (staged h mode g parent) (generatorStart g stmt) f out := by
  cases mode
  · rfl
  · simp only [ite_true,asyncGeneratorStart,Bind.bind]
    rw [Conventions.steps_iff]
    constructor
    · rintro ⟨_,_,update,tail⟩
      obtain ⟨rfl,rfl⟩ := (reset (Heap.get_set ..)).mp update
      exact tail
    · intro ran
      exact ⟨_,_,(reset (Heap.get_set ..)).mpr ⟨rfl,rfl⟩,ran⟩

def Started (h : Heap) (mode : Bool) (parent g : ObjectId) (stmt : Statement) (f : Heap) : Prop :=
  ∃ ctx rest, h.contexts = ctx :: rest ∧ h.objects g = none ∧ h.generators g = none ∧
    f = parked (staged h mode g parent) g ctx rest stmt

def allocate (mode : Bool) (parent : ObjectId) (stmt : Statement) :=
  Program.bind (alloc (initial mode parent)) fun g =>
    Program.bind (if mode then asyncGeneratorStart g stmt else generatorStart g stmt)
      fun _ => Program.done (Value.object g)

private theorem allocate_iff :
    Runs δ h (allocate mode parent stmt) f out ↔
    ∃ g, Started h mode parent g stmt f ∧ out = .ok (.object g) := by
  rw [allocate,Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,allocation,next⟩
    obtain ⟨g,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp allocation
    dsimp only [Conventions.continueWith] at next
    obtain ⟨_,_,start,done⟩ := Conventions.steps_iff.mp next
    obtain ⟨ctx,rest,top,vacant,rfl,rfl⟩ := start_iff.mp (start_both.mp start)
    rw [(staged_get ..).2.1] at top
    rw [(staged_get ..).2.2] at vacant
    cases done
    exact ⟨g,⟨ctx,rest,top,free,vacant,rfl⟩,rfl⟩
  · rintro ⟨g,⟨ctx,rest,top,free,vacant,rfl⟩,rfl⟩
    refine ⟨_,_,ArrayInstances.alloc_iff.mpr ⟨g,free,rfl,rfl⟩,?_⟩
    exact Runs.bind_normal ((start_both (mode := mode) (parent := parent) (h := h) (g := g) (stmt := stmt)).mpr (start_iff.mpr
      ⟨ctx,rest,(staged_get h mode g parent).2.1.trans top,by rw [(staged_get ..).2.2]; exact vacant,rfl,rfl⟩)) .done

/-- Exact order, including abrupt instantiation or prototype lookup. No
evaluation of the body occurs in this prefix of the generator lifecycle. -/
theorem evaluate_iff :
    Runs δ h (evaluateGeneratorBody r fn mode init stmt) f out ↔
    (∃ err, Runs δ h init f (.error err) ∧ out = .error err) ∨
    (∃ mid, Runs δ h init mid (.ok ()) ∧
      ((∃ err, Runs δ mid (getPrototypeFromConstructor r fn (fun realm => realm.generatorProto mode))
          f (.error err) ∧ out = .error err) ∨
        ∃ after parent g, Runs δ mid
          (getPrototypeFromConstructor r fn (fun realm => realm.generatorProto mode)) after (.ok parent) ∧
          Started after mode parent g stmt f ∧ out = .ok (.object g))) := by
  have eq : evaluateGeneratorBody r fn mode init stmt = Program.bind init fun _ =>
      Program.bind (getPrototypeFromConstructor r fn (fun realm => realm.generatorProto mode))
        (fun p => allocate mode p stmt) := by cases mode <;> rfl
  rw [eq,Conventions.question_iff]
  constructor
  · rintro (⟨mid,_,ok,rest⟩ | failed)
    · refine .inr ⟨mid,ok,?_⟩
      rcases Conventions.question_iff.mp rest with ⟨after,parent,found,next⟩ | failed
      · obtain ⟨g,info,eq⟩ := allocate_iff.mp next
        exact .inr ⟨after,parent,g,found,info,eq⟩
      · exact .inl failed
    · exact .inl failed
  · rintro (failed|⟨mid,ok,rest⟩)
    · exact .inr failed
    · refine .inl ⟨mid,(),ok,Conventions.question_iff.mpr ?_⟩
      rcases rest with failed|⟨after,parent,g,found,info,eq⟩
      · exact .inr failed
      · exact .inl ⟨after,parent,found,allocate_iff.mpr ⟨g,info,eq⟩⟩

end Ecma262.Runtime.GeneratorFunctions
