module

public import Ecma262.Runtime.Tail.Resources.BranchParameter

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Branch
open InvariantAudit.Callable (context)
open Lexical (atStack Room)
open EnvironmentRecords (store)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {h f : Heap} {r : Realm} {fn g obj : ObjectId} {v : Value}
    {s : FunctionSlots} {id : EnvId} {k : Nat}

def pending : Declarative := (Declarative.create none).put keyF (some ⟨.immutableBinding true,none⟩)
def cycle (fn : ObjectId) : Declarative :=
  pending.put keyF (some ⟨.immutableBinding true,some (.object fn)⟩)

structure Linked (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots) : Prop where
  next : Next r h
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function s ∧ c.realm = some r ∧
    c.callable = true
  recursive : h.envs s.scope = some (.declarative (cycle fn))

theorem Linked.stack (link : Linked h r fn s) (stack : ContextStack) :
    Linked (atStack h stack) r fn s := ⟨link.next.preserves rfl,link.live,link.recursive⟩

theorem space (room : Room h k) : Space h ⟨k⟩ ⟨k⟩ ⟨k+1⟩ := by
  obtain ⟨env,gen,clear⟩ := room k (Nat.le_refl _)
  exact ⟨env,gen,clear,(room _ (Nat.le_succ _)).2.1,by simp⟩

theorem Space.stack (room : Space h id g obj) (stack : ContextStack) :
    Space (atStack h stack) id g obj :=
  ⟨room.env,room.generator,room.clear,room.result,room.different⟩

theorem Space.kept (room : Space h id g obj) (live : h.objects i = some c) :
    (ready h r fn s id g obj v).objects i = some c := by
  have ng : i ≠ g := by intro eq;rw [eq,room.generator] at live;contradiction
  have no : i ≠ obj := by intro eq;rw [eq,room.result] at live;contradiction
  simp only [ready,init,spent,atStack,GeneratorAudit.afterYield,Heap.pauseGenerator,
    Heap.storeFrame,Enumeration.publish,Heap.beginGenerator,GeneratorAudit.marked,
    PromiseAudit.entered,begin,listStart,GeneratorAudit.installedFrame,registered,
    CallableAudit.frame,InvariantAudit.Callable.push,store,Heap.get_other _ _ _ _ ng,
    Heap.get_other _ _ _ _ no,live]

theorem Linked.more (link : Linked h r fn s) (room : Space h id g obj) (v : Value) :
    Linked (ready h r fn s id g obj v) r fn s := by
  obtain ⟨c,live,rest⟩ := link.live
  obtain ⟨u,intrinsic,record⟩ := link.next.live
  have ne : s.scope ≠ id := by
    intro eq
    have present := link.recursive
    rw [eq,room.env] at present
    contradiction
  refine ⟨⟨_,room.kept intrinsic,record⟩,⟨_,room.kept live,rest⟩,?_⟩
  exact (EnvironmentRecords.elsewhere ne).trans ((EnvironmentRecords.elsewhere ne).trans
    ((EnvironmentRecords.elsewhere ne).trans link.recursive))

theorem next_room (room : Room h k) (r : Realm) (fn : ObjectId) (s : FunctionSlots) (v : Value)
    (stack : ContextStack) :
    Room (atStack (ready h r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ v) stack) (k+2) := by
  intro i high
  obtain ⟨env,fresh,clear⟩ := room i (by omega)
  have ng : i ≠ k := by omega
  have no : i ≠ k+1 := by omega
  simp only [Lexical.Fresh,ready,init,spent,atStack,GeneratorAudit.afterYield,Heap.pauseGenerator,
    Heap.storeFrame,Enumeration.publish,Heap.beginGenerator,GeneratorAudit.marked,
    PromiseAudit.entered,begin,listStart,GeneratorAudit.installedFrame,registered,
    CallableAudit.frame,InvariantAudit.Callable.push,store,Heap.set,EnvId.mk.injEq,ObjectId.mk.injEq,
    ng,no,ite_false,env,fresh,clear,and_self]

/-- Temporary generator contexts are unwound before entry into the expression.
The saved iterator frame, including its suspended continuation, is independent
of all contexts beneath the running function. -/
theorem swap (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g obj : ObjectId) (v : Value) (stack other : ContextStack) :
    atStack (ready (atStack h stack) r fn s id g obj v) other =
    atStack (ready h r fn s id g obj v) other := by
  simp only [ready,init,spent,atStack,GeneratorAudit.afterYield,Heap.pauseGenerator,
    Heap.storeFrame,Enumeration.publish,Heap.beginGenerator,GeneratorAudit.marked,
    PromiseAudit.entered,begin,listStart,GeneratorAudit.installedFrame,registered,
    CallableAudit.frame,InvariantAudit.Callable.push,store,Heap.set]
  rfl

theorem stack (h : Heap) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (id : EnvId) (g obj : ObjectId) (v : Value) :
    (ready h r fn s id g obj v).contexts = context r fn s id :: h.contexts := rfl

end Ecma262.Runtime.Tail.Resources.Branch
