import Checks.TailTerminals
import Ecma262.Runtime.Tail.Resources.TerminalsUnbound

namespace Checks.TailTerminals
open Ecma262 Runtime Runtime.Tail.Resources Runtime.Tail.Resources.Forwarding
open Runtime.RealmLayout Runtime.RealmStages Checks.RealmLayout
open InvariantAudit.Callable (context entered)
open Checks.TailForwarding (chain through member)
open Checks.TailMixed (nested returns)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def beforeSuper (compact : Bool) (a : Site) (n : Nat) (args : List Value) (recv : Value) :
    Program Value := do
  let .object fn ← instantiateArrowFunctionExpression (nested a.realm) none | required none
  TailForwarding.invoke compact a n ⟨fn,recv,args⟩

/-- Start precisely at the derived body entry, before this has been
initialized. This tests the captured arrow and the forwarding history,
without assuming or fabricating a particular derived class definition.
The fresh error is an object allocated by exposeThrow. -/
theorem uninitialized (r : Realm) (h : Heap) (k : Nat) (room : Lexical.Room h k)
    (actor : ObjectId) (link : Public ⟨r,actor⟩ h)
    (ctor target : ObjectId) (slots : FunctionSlots) (strict : slots.thisMode = .strict)
    (recv : Value) (args : List Value) (n : Nat) :
    let site := Site.mk r actor
    let parent := entered r ctor slots target h ⟨k⟩
    let err := ObjectId.mk (k+2)
    ∃ f,
      (∀ compact, Runs (stageDispatch r) parent (beforeSuper compact site n args recv)
        f (.error (.thrown (.object err)))) ∧
      f.contexts = parent.contexts ∧ f.envs ⟨k⟩ = parent.envs ⟨k⟩ ∧
      f.objects err = some (errorCell (r.errorProto (.native .referenceError))) := by
  intro site parent err
  let ctx := context r ctor slots ⟨k⟩
  let fn := ObjectId.mk k
  let it := ObjectId.mk (k+1)
  let child := EnvId.mk (k+1)
  let start := Mixed.created parent ctx ⟨k⟩ (nested r) fn
  let s := ArrowAudit.closure parent ctx ⟨k⟩ (nested r)
  let m := CallableAudit.afterSetup start r fn s args child it
  let f := stacked (m.set err (errorCell (r.errorProto (.native .referenceError)))) parent.contexts
  let x := Effects.Target.mk fn recv args
  let env := FunctionEnv.create ctor (slots.thisMode == .lexical) slots.scope (some target)
  have free : parent.objects fn = none := (room k (Nat.le_refl _)).2.1
  have create : Runs (stageDispatch r) parent
      (instantiateArrowFunctionExpression (nested r) none) start (.ok (.object fn)) :=
    (ArrowAudit.instantiate _ _).mpr ⟨fn,⟨ctx,⟨k⟩,JSString.empty,rfl,rfl,free,rfl,rfl⟩,rfl⟩
  have allocation : Kept h start := by
    intro o c seen
    have diff : o ≠ fn := by
      rintro rfl
      change h.objects _ = none at free
      rw [free] at seen
      contradiction
    simp only [start,Mixed.created,ArrowAudit.installed,FunctionDefinitionAudit.created,
      Heap.set,diff,ite_false]
    exact seen
  have linked : Terminals.Linked start {} fn r s (CallableAudit.code (Lexical.statement r false)) :=
    ⟨⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,(returns r).compiled parent ctx ⟨k⟩⟩
  have shape : CallableAudit.Concise s := (returns r).shape parent ctx ⟨k⟩
  have stored : start.envs s.scope = some (.function env) := EnvironmentRecords.at_store
  have unset : env.thisBinding = .uninitialized := by simp [env,FunctionEnv.create,strict]
  have access := link.retained allocation
  have links := member access n
  have distinct : child ≠ ⟨k⟩ := by simp [child]
  have vacant (j : Nat) (high : k < j) : start.objects ⟨j⟩ = none := by
    have ne : j ≠ k := by omega
    simp only [start,Mixed.created,ArrowAudit.installed,FunctionDefinitionAudit.created,
      Heap.set,fn,ObjectId.mk.injEq,ne,ite_false]
    exact (room j (by omega)).2.1
  have fresh : Lexical.Fresh start child it := by
    refine ⟨?_,vacant _ (by omega),(room (k+1) (by omega)).2.2⟩
    exact (EnvironmentRecords.elsewhere distinct).trans (room (k+1) (by omega)).1
  have avail : m.objects err = none := by
    have diff : err ≠ it := by simp [err,it]
    simp only [m,CallableAudit.afterSetup,Heap.storeFrame,Heap.set,diff,ite_false]
    exact vacant _ (by omega)
  have execution : Runs (stageDispatch r) start (around x (chain site n)).invoke f
      (.error (.thrown (.object err))) :=
    (linked.before_super shape stored unset links).mpr ⟨child,it,err,fresh,avail,rfl,rfl⟩
  have ok : Terminals.Terminal (stageDispatch r) start x :=
    (linked.arrow shape (.receiver r) args).toTerminal
  have agree := ok.agrees links
  have journey := agree.route (agree.original.mp execution)
  refine ⟨f,fun compact => create.bind_normal (through access journey compact),rfl,?_,Heap.get_set ..⟩
  exact EnvironmentRecords.elsewhere (Ne.symm distinct)

end Checks.TailTerminals
