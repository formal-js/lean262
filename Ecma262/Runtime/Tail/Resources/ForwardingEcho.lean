module

public import Ecma262.Runtime.Tail.Resources.ForwardingPublic

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open Effects (Target)
open GeneratorAudit (echo parked changed)
open GeneratorFunctions (Suspended initial)
open PromiseAudit (Code)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {start r home : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h f : Heap} {ctx : ExecutionContext} {sites : List Site}
  {g fn proto : ObjectId} {x v : Value} {op : GeneratorMethod}
local notation "machine" => ecmaDispatch start opts host policy

theorem Mobile.echo (normal : Enumeration.ResultMethods δ)
    (sync : (stacked h [ctx]).generatorKind = some false) (home : Realm) (v : Value) :
    Mobile δ h ctx (GeneratorAudit.echo home v) := by
  have yieldValue := Mobile.yielding normal sync home v
  have left : Mobile δ h ctx (Program.bind (yieldOp home v)
      fun y => .done (Completion.returnValue y)) :=
    yieldValue.bind fun _ _ _ _ => Mobile.finish _
  unfold GeneratorAudit.echo ArrayFromAsync.task completed
  apply left.capture.bind
  intro xs m x work
  obtain ⟨ans,_,raw⟩ := ArgumentAudit.captured work
  rcases Conventions.question_iff.mp raw with ⟨_,_,early,_⟩|⟨_,early,_⟩ <;>
    exact False.elim (GeneratorAudit.no_result normal
      (h := stacked h (ctx :: xs)) sync early)

/-- A direct call of a borrowed Generator.prototype method. Arbitrary
leading forwarding sites may be present in addition to this call. -/
def method (fn g : ObjectId) (args : List Value) : Target := ⟨fn,.object g,args⟩

theorem first (links : ∀ a ∈ sites, a.live h)
    (code : Code r h fn (.generatorMethod false .next))
    (pending : Suspended h g false proto (echo home x)) (args : List Value) :
    Agrees machine h sites (method fn g args) := by
  obtain ⟨ctx,saved⟩ := pending.saved
  let d : Resume := ⟨g,initial false proto,{asynchronous := false},
    GeneratorFunctions.frame ctx g (echo home x)⟩
  have live : d.Live h .next :=
    ⟨pending.instanceCell,rfl,rfl,rfl,rfl,.inr ⟨rfl,rfl⟩,saved⟩
  apply direct (Resume.ready links code d args) code
  have plain : Enumeration.ResultMethods machine := fun _ _ _ _ _ => rfl
  exact live.transport (v := argument args 0) (Mobile.echo plain (live.synchronous rfl) home x)

theorem second (links : ∀ a ∈ sites, a.live h)
    (code : Code r h fn (.generatorMethod false op))
    (pending : parked h g proto home) (v : Value) :
    Agrees machine h sites (method fn g [v]) := by
  obtain ⟨present,ctx,saved⟩ := pending
  let d : Resume := ⟨g,changed (initial false proto) {asynchronous := false} .suspendedYield,
    {asynchronous := false, state := .suspendedYield},⟨ctx,GeneratorAudit.rest home⟩⟩
  have live : d.Live h op := ⟨present,rfl,rfl,rfl,rfl,.inl rfl,saved⟩
  have body : Mobile machine (d.start h) d.frame.context (d.body op v) := by
    change Mobile _ _ _ (GeneratorAudit.rest home (op.input v))
    rw [GeneratorAudit.receives]
    exact .finish _
  apply direct (Resume.ready links code d [v]) code
  cases op <;> exact live.transport body

/-- The two programs in Agrees differ in their internal invocation
graph. Every heap effect of the borrowed method is still observable. -/
structure Routed (δ : Dispatch) (h : Heap) (sites : List Site) (x : Target)
    (f : Heap) (out : Outcome Value) : Prop extends Agrees δ h sites x where
  nested : Runs δ h (around x sites).invoke f out
  bounded : Runs δ h (run .bounded (around x sites)) f out

theorem Agrees.route {x : Target} {out : Outcome Value} (ok : Agrees δ h sites x)
    (go : Runs δ h (call (.object x.fn) x.recv x.args) f out) :
    Routed δ h sites x f out := ⟨ok,ok.original.mpr go,ok.compact.mpr go⟩

end Ecma262.Runtime.Tail.Resources.Forwarding
