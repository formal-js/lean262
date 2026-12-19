module

public import Ecma262.Runtime.Tail.Resources.ScriptBranchScope

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Branch (keyF keyX count Next Compiled Space ready filled stage reference target)
open Lexical (Room atStack short)
open InvariantAudit.Callable (context)
open Effects (released)
open EnvironmentRecords (store at_store)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {h f : Heap} {r : Realm} {s : FunctionSlots} {fn g obj : ObjectId}
  {id : EnvId} {m n k i : Nat} {t : OrdinaryFunctionSyntax} {δ : Dispatch}

/-- The binding and script association survive arbitrary many parameter
instantiations. The declarative component here belongs to a Global
Environment Record, so identifier resolution goes through its own methods. -/
structure Global (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (i m : Nat) :
    Prop where
  intrinsic : Next r h
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function s ∧ c.realm = some r ∧
    c.callable = true
  scope : s.scope = r.globalEnv
  origin : s.origin = some (.script i)
  env : h.envs s.scope = some (.global (linked r m fn))

theorem Global.stack (link : Global h r s fn i m) (xs : ContextStack) :
    Global (atStack h xs) r s fn i m :=
  ⟨link.intrinsic.preserves rfl,link.live,link.scope,link.origin,link.env⟩

theorem Global.activation (link : Global h r s fn i m) (room : Space h id g obj) (n : Nat) :
    Global (ready h r fn s id g obj (count n)) r s fn i m := by
  obtain ⟨c,live,rest⟩ := link.live
  obtain ⟨u,intrinsic,record⟩ := link.intrinsic.live
  have diff : s.scope ≠ id := by
    intro eq
    have present := link.env
    rw [eq,room.env] at present
    contradiction
  exact ⟨⟨_,room.kept intrinsic,record⟩,⟨_,room.kept live,rest⟩,link.scope,link.origin,
    (EnvironmentRecords.elsewhere diff).trans ((EnvironmentRecords.elsewhere diff).trans
      ((EnvironmentRecords.elsewhere diff).trans link.env))⟩

theorem closure (next : Next r h) (blank : h.envs r.globalEnv = some (.global (givenX r m)))
    (room : Room h k) (t : OrdinaryFunctionSyntax) (i : Nat) :
    Global (closed h r i m t ⟨k⟩) r (slots h r i m t) ⟨k⟩ i m ∧
    Room (closed h r i m t ⟨k⟩) (k+1) := by
  have ne := next.other (g := ⟨k⟩) ((room k (Nat.le_refl _)).2.1)
  refine ⟨⟨next.preserves ?_,⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,rfl,rfl,at_store⟩,?_⟩
  · simp only [closed,installed,ArrowAudit.installed,FunctionDefinitionAudit.created,
      global,store,Heap.get_other _ _ _ _ ne]
    rfl
  · intro j high
    obtain ⟨env,obj,gen⟩ := room j (by omega)
    have diff : j ≠ k := by omega
    have other : (⟨j⟩ : EnvId) ≠ r.globalEnv := by
      intro eq; rw [eq,blank] at env; contradiction
    simp only [Lexical.Fresh,closed,installed,ArrowAudit.installed,FunctionDefinitionAudit.created,
      global,store,Heap.set,reserved,entered,atStack,ObjectId.mk.injEq,other,diff,
      ite_false,env,obj,gen,and_self]

/-- Read x, select F and compute the call receiver in either lexical
setting. The x result here need not coincide with the global input. -/
structure Lookup (δ : Dispatch) (h : Heap) (r : Realm) (s : FunctionSlots)
    (fn : ObjectId) (n : Nat) : Prop where
  x : Runs δ h (evalValue r Branch.readX) h (.ok (count n))
  name : Runs δ h Branch.readF h (.ok (reference s))
  value : Runs δ h (readOperand r (reference s)) h (.ok (.object fn,reference s))
  receiver : Runs δ h (callReceiver (reference s)) h (.ok .undefined)
  callable : Runs δ h (isCallable (.object fn)) h (.ok true)

theorem Global.lookup (link : Global h r s fn i m)
    (nx : Runs δ h (resolveBinding keyX true) h (.ok ⟨.binding id keyX,true⟩))
    (vx : Runs δ h (getBindingValue id keyX true) h (.ok (count n)))
    (nf : Runs δ h (resolveBinding keyF true) h (.ok ⟨.binding s.scope keyF,true⟩)) :
    Lookup δ h r s fn n := by
  have xref : Runs δ h Branch.readX h (.ok (.ref ⟨.binding id keyX,true⟩)) :=
    nx.bind_normal .done
  have pair : Runs δ h (readOperand r (.ref ⟨.binding id keyX,true⟩)) h
      (.ok (count n,.ref ⟨.binding id keyX,true⟩)) := vx.bind_normal .done
  have read : Runs δ h (getBindingValue s.scope keyF true) h (.ok (.object fn)) :=
    Conventions.repeat_iff.mpr (.stop (.step (.readEnv link.env) (.step .resolve .done)))
  obtain ⟨_,live,_,_,yes⟩ := link.live
  refine ⟨xref.bind_normal (pair.bind_normal .done),nf.bind_normal .done,read.bind_normal .done,
    .step (.readEnv link.env) .done,?_⟩
  rw [←yes]
  exact .step (.read live) .done

theorem Global.outer (link : Global h r s fn i m)
    (top : h.contexts.head? = some (scriptContext r i)) : Lookup δ h r s fn m := by
  apply link.lookup (id := s.scope)
  · exact EnvironmentRecords.resolve_iff.mpr ⟨_,_,top,congrArg some link.scope.symm,
      .found link.env .done⟩
  · exact Conventions.repeat_iff.mpr (.stop (.step (.readEnv link.env) (.step .resolve .done)))
  · exact EnvironmentRecords.resolve_iff.mpr ⟨_,_,top,congrArg some link.scope.symm,
      .found link.env .done⟩

theorem Global.inner (link : Global h r s fn i m) (room : Space h id g obj) (n : Nat) :
    Lookup δ (ready h r fn s id g obj (count n)) r s fn n := by
  have current := link.activation room n
  have top : (ready h r fn s id g obj (count n)).contexts.head? =
      some (context r fn s id) := rfl
  have localSlot : (ready h r fn s id g obj (count n)).envs id =
      some (.function (filled fn s (count n))) := at_store
  apply current.lookup (id := id)
  · exact EnvironmentRecords.resolve_iff.mpr ⟨_,_,top,rfl,.found localSlot .done⟩
  · exact Conventions.repeat_iff.mpr (.stop (.step (.readEnv localSlot) (.step .resolve .done)))
  · exact EnvironmentRecords.resolve_iff.mpr
      ⟨_,_,top,rfl,.outer localSlot .done (.found current.env .done)⟩

end Ecma262.Runtime.Tail.Resources.ScriptBranch
