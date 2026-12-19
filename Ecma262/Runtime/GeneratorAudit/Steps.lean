module

public import Ecma262.Runtime.GeneratorAudit.Public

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

open GeneratorFunctions (Suspended)

def marked (h : Heap) (g : ObjectId) (c : Cell) (s : GeneratorSlots) : Heap :=
  h.set g (changed c s .executing)

/-- The old frame has already been removed when the first statement
executes. Before any user code, all three methods reject reentry. -/
theorem reentry (ctx : ExecutionContext) (active : ctx.generator = some g)
    (sync : s.asynchronous = false) (h : Heap) (gCell : Cell)
    (plain : gCell.undefinedSlots.contains "AsyncGeneratorState" = false) :
    let begin := (marked h g gCell s).beginGenerator g ctx
    begin.generators g = none ∧ begin.generatorKind = some false ∧
      ∀ op v r brand f out, applyTo δ r op (.object g) v brand begin f out ↔
        f = begin ∧ out = .error (.fault .typeError) := by
  intro begin
  have live : begin.objects g = some (changed gCell s .executing) := h.get_set _ _
  refine ⟨by simp [begin,Heap.beginGenerator,Heap.storeFrame],?_,?_⟩
  · have stack : begin.contexts = ctx :: h.contexts := rfl
    simp [Heap.generatorKind,stack,active,live,changed,sync] at plain ⊢
    exact plain
  · intro op v r brand f out
    refine rejected ⟨_,live,?_⟩
    intro slots found
    cases found
    exact .inr (.inr rfl)

def afterYield (mid : Heap) (stack : ContextStack) (g : ObjectId)
    (ctx : ExecutionContext) (resume : Outcome Value → Statement) (v : Value)
    (latest : Cell) (slots : GeneratorSlots) : Heap :=
  (mid.pauseGenerator g stack ⟨ctx,resume⟩ (.yielding v)).set g (changed latest slots .suspendedYield)

def afterFinish (mid : Heap) (stack : ContextStack) (g : ObjectId)
    (latest : Cell) (slots : GeneratorSlots) : Heap :=
  ({mid with contexts := stack} : Heap).set g (changed latest slots .completed)

/-- An exact characterization of a single generator resumption. `mid` is
the heap just reached by the body. No preservation of ordinary object
properties, bindings or other generators is postulated. In particular
an abrupt resumption can *yield* and a normal one can *throw*. -/
def BodyStep (δ : Dispatch) (r : Realm) (g : ObjectId) (stack : ContextStack)
    (body : Statement) : Effect Value := fun start f out =>
  ∃ mid latest slots, mid.objects g = some latest ∧ latest.generatorSlots = some slots ∧
    ((∃ result, Runs δ start body mid (.ok result) ∧
      finish r result (afterFinish mid stack g latest slots) f out) ∨
     (∃ ctx resume v, Suspends δ start body mid (.yielding v) resume ∧
       mid.contexts = ctx :: stack ∧
       f = afterYield mid stack g ctx resume v latest slots ∧ out = .ok v))

private theorem body_iff {frame : GeneratorFrame}
    (saved : h.generators g = some frame) :
    followed (drive δ g input) (deliver r g) h f out ↔
      BodyStep δ r g h.contexts (frame.resume input) (h.beginGenerator g frame.context) f out := by
  constructor
  · rintro (⟨_,_,⟨_,mid,found,done|pause⟩,tail⟩|⟨_,⟨_,_,_,done|pause⟩,_⟩)
    · cases saved.symm.trans found
      obtain ⟨_,term,rfl,eq⟩ := done
      cases eq
      rcases tail with ⟨_,_,⟨_,_,live,slots,rfl,_⟩,res⟩|⟨_,⟨_,_,_,_,_,bad⟩,_⟩
      · exact ⟨mid,_,_,live,slots,.inl ⟨_,term,res⟩⟩
      · contradiction
    · cases saved.symm.trans found
      obtain ⟨ctx,point,k,susp,stack,rfl,eq⟩ := pause
      cases eq
      cases point with
      | awaitAt _ => exact False.elim tail
      | yielding v =>
        rcases tail with ⟨_,_,⟨_,_,live,slots,rfl,_⟩,res⟩|⟨_,⟨_,_,_,_,_,bad⟩,_⟩
        · exact ⟨mid,_,_,live,slots,.inr ⟨_,_,_,susp,stack,res⟩⟩
        · contradiction
    · obtain ⟨_,_,_,bad⟩ := done; contradiction
    · obtain ⟨_,_,_,_,_,_,bad⟩ := pause; contradiction
  · rintro ⟨mid,latest,slots,live,found,⟨_,term,res⟩|⟨_,_,_,susp,stack,rfl,rfl⟩⟩
    · refine .inl ⟨_,_,⟨_,_,saved,.inl ⟨_,term,rfl,rfl⟩⟩,?_⟩
      exact .inl ⟨_,(),⟨latest,slots,live,found,rfl,rfl⟩,res⟩
    · refine .inl ⟨_,_,⟨_,_,saved,.inr ⟨_,_,_,susp,stack,rfl,rfl⟩⟩,?_⟩
      exact .inl ⟨_,(),⟨latest,slots,live,found,rfl,rfl⟩,rfl,rfl⟩

theorem entered_iff {frame : GeneratorFrame} (live : h.objects g = some c)
    (found : c.generatorSlots = some s) (saved : h.generators g = some frame) :
    entered δ r g input h f out ↔
      BodyStep δ r g h.contexts (frame.resume input)
        ((marked h g c s).beginGenerator g frame.context) f out := by
  unfold entered
  rw [put_at live found]
  exact body_iff (h := marked h g c s) saved

/-- The value sent to next at suspended-start is not passed to the
generator body. This uses the frame saved by GeneratorStart. -/
theorem first {proto : ObjectId} {body : Statement} (created : Suspended h g false proto body)
    (v : Value) :
    ∃ ctx, h.generators g = some (GeneratorFunctions.frame ctx g body) ∧
      ∀ f out, Runs dispatch h (generatorMethod r .next (.object g) v) f out ↔
        BodyStep dispatch r g h.contexts body
          ((marked h g (GeneratorFunctions.initial false proto) {asynchronous := false}).beginGenerator
            g {ctx with generator := some g}) f out := by
  obtain ⟨ctx,saved⟩ := created.saved
  refine ⟨ctx,saved,?_⟩
  intro f out
  change run dispatch _ _ _ _ ↔ _
  rw [method_iff,accepted created.instanceCell rfl rfl rfl (by decide)]
  exact entered_iff (r := r) (input := .ok v) created.instanceCell rfl saved

/-- At suspended-yield the exact completion is sent to the saved
continuation, including return and throw sent into a finally block. -/
theorem again {frame : GeneratorFrame}
    (live : h.objects g = some c) (found : c.generatorSlots = some s)
    (sync : s.asynchronous = false) (right : s.brand = none) (ready : s.state = .suspendedYield)
    (saved : h.generators g = some frame) (op : GeneratorMethod) (v : Value) :
    Runs dispatch h (generatorMethod r op (.object g) v) f out ↔
      BodyStep dispatch r g h.contexts (frame.resume (op.input v))
        ((marked h g c s).beginGenerator g frame.context) f out := by
  change run dispatch _ _ _ _ ↔ _
  rw [method_iff,accepted live found sync right (by simp [ready]),ready]
  cases op <;> exact entered_iff live found saved

end Ecma262.Runtime.GeneratorAudit
