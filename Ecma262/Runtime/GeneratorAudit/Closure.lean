module

public import Ecma262.Runtime.GeneratorAudit.Public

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

open GeneratorFunctions (frame parked start_iff)

def reserved (proto : ObjectId) (brand : Option JSString) (extra : Cell) : Cell :=
  {extra with base := Ordinary.create (some proto), generatorSlots := some {asynchronous := false,brand}}

def blank (ctx : ExecutionContext) : ExecutionContext :=
  {realm := ctx.realm, origin := ctx.origin}

def installedFrame (h : Heap) (g : ObjectId) (proto : ObjectId) (brand : Option JSString)
    (extra : Cell) (ctx : ExecutionContext) (body : Statement) : Heap :=
  (h.set g (reserved proto brand extra)).storeFrame g (some (frame (blank ctx) g body))

/-- CreateIteratorFromClosure. The callee context inherits the caller's
realm and ScriptOrModule but has no Function. Its body has not executed.
The other cell fields come from the caller's choice of additional slots. -/
theorem creation (body : Statement) (proto : ObjectId) (extra : Cell) {o : Outcome ObjectId} :
    Runs δ h (createIteratorFromClosure body brand proto extra) f o ↔
      ∃ ctx g, h.contexts.head? = some ctx ∧ h.objects g = none ∧ h.generators g = none ∧
        f = installedFrame h g proto brand extra ctx body ∧ o = .ok g := by
  simp only [createIteratorFromClosure,Bind.bind]
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,g,make,next⟩|⟨_,make,_⟩) <;>
      change run δ (alloc (reserved proto brand extra)) _ _ _ at make <;>
      rw [run_alloc] at make <;> obtain ⟨_,free,rfl,eq⟩ := make
    · cases eq
      obtain ⟨ctx,top,go⟩ := EnvironmentRecords.context_iff.mp next
      rcases Conventions.question_iff.mp go with ⟨_,_,entry,tail⟩|⟨_,entry,_⟩ <;>
        obtain ⟨_,started,rfl⟩ := GlobalAudit.restored.mp entry <;>
        obtain ⟨_,_,stack,clear,rfl,eq⟩ := start_iff.mp started
      · cases stack; cases tail; exact ⟨ctx,_,top,free,clear,rfl,rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨ctx,g,top,free,clear,rfl,rfl⟩
    refine .inl ⟨_,_,.step (.alloc free) .done,?_⟩
    refine EnvironmentRecords.context_iff.mpr ⟨ctx,top,?_⟩
    exact .step .contexts (.step .replaceContexts (.step .contexts (.step .replaceContexts
      (.saveGenerator clear (.step .replaceContexts .done)))))

theorem unbranded {body : Statement} {proto : ObjectId}
    (made : Runs δ h (createIteratorFromClosure body none proto) f (.ok g)) :
    GeneratorFunctions.Suspended f g false proto body := by
  obtain ⟨ctx,_,_,_,_,rfl,eq⟩ := (creation ..).mp made
  cases eq
  exact ⟨Heap.get_set ..,blank ctx,by simp [installedFrame,Heap.storeFrame]⟩

end Ecma262.Runtime.GeneratorAudit
