module

public import Ecma262.Runtime.Tail.Resources.ForwardingMobile

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open Effects (Target)
open GeneratorAudit (BodyStep afterFinish afterYield marked changed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A resumption through one of the synchronous Generator prototype
methods. This includes the first next and all methods at a yielded value.
The suspended continuation receives the specified completion, not just
its value. -/
structure Resume where
  g : ObjectId
  cell : Cell
  slots : GeneratorSlots
  frame : GeneratorFrame

def Resume.start (d : Resume) (h : Heap) :=
  (marked h d.g d.cell d.slots).beginGenerator d.g d.frame.context

structure Resume.Live (d : Resume) (h : Heap) (op : GeneratorMethod) : Prop where
  instanceCell : h.objects d.g = some d.cell
  found : d.cell.generatorSlots = some d.slots
  sync : d.slots.asynchronous = false
  plain : d.cell.undefinedSlots.contains "AsyncGeneratorState" = false
  right : d.slots.brand = none
  valid : d.slots.state = .suspendedYield ∨ d.slots.state = .suspendedStart ∧ op = .next
  saved : h.generators d.g = some d.frame

def Resume.body (d : Resume) (op : GeneratorMethod) (arg : Value) :=
  d.frame.resume (op.input arg)

def Resume.target (d : Resume) (fn : ObjectId) (args : List Value) : Target :=
  ⟨fn,.object d.g,args⟩

variable {δ : Dispatch} {h f : Heap} {ctx : ExecutionContext} {d : Resume}
  {g fn : ObjectId} {r : Realm} {op : GeneratorMethod} {v : Value}
  {opts : ScriptSyntax.Options} {initial : Realm} {host : Host} {policy : Option Sort.Policy}
  {out : Outcome Value} {sites : List Site} {args : List Value}
local notation "machine" => ecmaDispatch initial opts host policy

theorem Resume.Live.stack (ok : d.Live h op) (xs : ContextStack) : d.Live (stacked h xs) op :=
  ⟨ok.instanceCell,ok.found,ok.sync,ok.plain,ok.right,ok.valid,ok.saved⟩

theorem Resume.Live.synchronous (ok : d.Live h op)
    (connected : d.frame.context.generator = some d.g) :
    (stacked (d.start h) [d.frame.context]).generatorKind = some false :=
  (GeneratorAudit.reentry (δ := ecmaDispatch d.frame.context.realm {}) d.frame.context
    connected ok.sync h d.cell ok.plain).2.1

theorem Resume.Live.method (ok : d.Live h op) :
    Runs machine h (generatorMethod r op (.object d.g) v) f out ↔
    BodyStep machine r d.g h.contexts (d.body op v) (d.start h) f out := by
  have outside : d.slots.state ≠ .executing := by
    rcases ok.valid with e|⟨e,_⟩ <;> simp [e]
  change ReferenceRecords.run machine _ h f out ↔ _
  rw [GeneratorAudit.method_iff,GeneratorAudit.accepted ok.instanceCell ok.found ok.sync ok.right outside]
  rcases ok.valid with e|⟨e,rfl⟩
  · rw [e]
    cases op <;> exact GeneratorAudit.entered_iff ok.instanceCell ok.found ok.saved
  · rw [e]
    exact GeneratorAudit.entered_iff ok.instanceCell ok.found ok.saved

private theorem finished {completion : Completion}
    (go : GeneratorAudit.finish r completion h f out) (xs : ContextStack) :
    f.contexts = h.contexts ∧ GeneratorAudit.finish r completion (stacked h xs) (stacked f xs) out := by
  cases completion with
  | normal | returnValue =>
    obtain ⟨id,free,rfl,rfl⟩ := go
    exact ⟨rfl,id,free,rfl,rfl⟩
  | throw =>
    obtain ⟨rfl,rfl⟩ := go
    exact ⟨rfl,rfl,rfl⟩
  | _ => exact False.elim go

/-- A real generator drive consumes the old frame. On suspension it stores
the same context and residual program on either stack. A finishing drive
can allocate in the borrowed method's realm or propagate a thrown value. -/
theorem Resume.Live.transport (ok : d.Live h op)
    (body : Mobile machine (d.start h) d.frame.context (d.body op v)) :
    Transport machine h (generatorMethod r op (.object d.g) v) := by
  intro xs ys f out eq run
  rw [(ok.stack xs).method] at run
  obtain ⟨mid,c,s,found,slots,go⟩ := run
  rcases go with ⟨result,done,finish⟩|⟨active,resume,w,pause,top,rfl,rfl⟩
  · obtain ⟨_,moved⟩ := body.run eq.active done
    obtain ⟨stack,term⟩ := finished finish ys
    exact ⟨stack,(ok.stack ys).method.mpr
      ⟨stacked mid (d.frame.context :: ys),c,s,found,slots,.inl ⟨result,moved,term⟩⟩⟩
  · obtain ⟨header,moved⟩ := body.pause eq.active pause
    have same : active = d.frame.context := (List.cons.inj (top.symm.trans header)).1
    cases same
    exact ⟨rfl,(ok.stack ys).method.mpr
      ⟨stacked mid (d.frame.context :: ys),c,s,found,slots,.inr ⟨_,resume,w,moved,rfl,rfl,rfl⟩⟩⟩

theorem Resume.ready (links : ∀ a ∈ sites, a.live h)
    (method : PromiseAudit.Code r h fn (.generatorMethod false op)) (d : Resume)
    (args : List Value) : Ready h sites (d.target fn args) := by
  obtain ⟨c,found,tag,_,yes⟩ := method.live
  exact ⟨links,c,found,yes,by simp [owner,tag]⟩

/-- Arbitrary repeated and borrowed forwarding methods. All heaps and
abrupt results correspond, without determinacy of allocation or callbacks. -/
theorem Resume.equivalent (links : ∀ a ∈ sites, a.live h)
    (method : PromiseAudit.Code r h fn (.generatorMethod false op)) (ok : d.Live h op)
    (body : Mobile machine (d.start h) d.frame.context (d.body op (argument args 0))) :
    Runs machine h (around (d.target fn args) sites).invoke f out ↔
    Runs machine h (run .bounded (around (d.target fn args) sites)) f out := by
  apply Forwarding.equivalent (ready links method d args)
  apply builtin method
  cases op <;> exact ok.transport body

end Ecma262.Runtime.Tail.Resources.Forwarding
