module

public import Ecma262.Runtime.Tail.Resources.Mixed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open Lexical (Room Fresh atStack)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {h f : Heap} {r : Realm} {opts : ScriptSyntax.Options}
  {id : EnvId} {ctx : ExecutionContext} {t : OrdinaryFunctionSyntax} {k : Nat}

private theorem next (room : Room h k) (ctx : ExecutionContext) (id : EnvId)
    (t : OrdinaryFunctionSyntax) :
    Room (destination h ctx id t ⟨k⟩) (k+1) := by
  intro i high
  obtain ⟨env,obj,gen⟩ := room i (by omega)
  have diff : i ≠ k := by omega
  simp only [Fresh,destination,Effects.released,created,ArrowAudit.installed,
    FunctionDefinitionAudit.created,Heap.set,ObjectId.mk.injEq,diff,ite_false,env,obj,gen,and_self]

private theorem args_free (room : Room h k) (r : Realm) :
    (withArgs h r ⟨k⟩).objects ⟨k+1⟩ = none := by
  have ne : k+1 ≠ k := by omega
  simp only [withArgs,Heap.set,ObjectId.mk.injEq,ne,ite_false]
  exact (room _ (Nat.le_succ _)).2.1

private theorem after_setup (room : Room h k) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (recv : Value) :
    Room (ready h r fn s ⟨k⟩ recv ⟨k⟩ ⟨k+1⟩) (k+2) := by
  intro i high
  obtain ⟨env,obj,gen⟩ := room i (by omega)
  have diff : i ≠ k := by omega
  have later : i ≠ k+1 := by omega
  simp only [Fresh,ready,argumentHeap,withArgs,boundHeap,entry,EnvironmentRecords.store,
    Heap.set,Heap.storeFrame,ObjectId.mk.injEq,EnvId.mk.injEq,diff,later,ite_false,
    env,obj,gen,and_self]

/-- Allocate the arguments object, the outer iterator, the arrow object, the
inner iterator and both environments. Only a supply of fresh identifiers is
required of the heap. -/
theorem exists_activation (room : Room h k) (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (recv : Value) (p : ReturnsThis opts t) :
    ∃ f, Activation h r fn s ⟨k⟩ recv ⟨k⟩ ⟨k+1⟩ p f := by
  have space := after_setup room r fn s recv
  have child := next space (context r fn s ⟨k⟩) ⟨k⟩ t
  have free := room k (Nat.le_refl _)
  exact ⟨_,free.1,free.2.1,args_free room r,(room _ (Nat.le_succ _)).2.2,
    ⟨⟨k+2⟩,⟨k+3⟩,⟨k+3⟩,(space _ (Nat.le_refl _)).2.1,child _ (Nat.le_refl _),rfl⟩⟩

end Ecma262.Runtime.Tail.Resources.Mixed
