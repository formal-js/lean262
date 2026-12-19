module

public import Ecma262.Runtime.Tail.Resources.Compact
public import Ecma262.Runtime.EnvironmentRecords.Private
public import Ecma262.Runtime.Methods

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources
open EnvironmentRecords
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h f : Heap} {s t : ContextStack}
  {i j : EnvId} {e : Environment}

theorem receiver (path : Receiver h i j e) (t : ContextStack) :
    Receiver {h with contexts := t} i j e := by
  induction path with
  | here entry yes => exact .here entry yes
  | skip entry no outer _ ih => exact .skip entry no outer ih

theorem currentThis (agree : Agreement h.contexts t) (cur : CurrentThis h j e) :
    CurrentThis {h with contexts := t} j e := by
  obtain ⟨ctx,k,head,start,path⟩ := cur
  exact ⟨_,_,agree.top.symm.trans head,start,receiver path t⟩

namespace Stable

theorem finish (out : Outcome α) : Stable (Program.endWith out) := by
  intro δ h f result t agree steps
  cases steps
  exact ⟨rfl,.done⟩

theorem done (v : α) : Stable (Program.done v) := finish _

theorem result (r : Result α) : Stable (Program.fromResult r) := by
  cases r <;> exact finish _

theorem assertion (x : Option α) : Stable (required x) := by
  intro δ h f result t agree steps
  obtain ⟨_,rfl,rfl,rfl⟩ := issued steps
  exact ⟨rfl,.step .resolve .done⟩

theorem readObject (obj : ObjectId) : Stable (read obj) := by
  intro δ h f out t agree steps
  obtain ⟨_,cell,rfl,rfl⟩ := issued steps
  exact ⟨rfl,.step (.read cell) .done⟩

theorem readRecord (i : EnvId) : Stable (readEnv i) := by
  intro δ h f out t agree steps
  obtain ⟨_,env,rfl,rfl⟩ := issued steps
  exact ⟨rfl,.step (.readEnv env) .done⟩

theorem writeRecord (i : EnvId) (e : Environment) : Stable (writeEnv i e) := by
  intro δ h f out t agree steps
  obtain ⟨⟨_,env⟩,rfl,rfl⟩ := issued steps
  exact ⟨rfl,.step (.writeEnv env) .done⟩

/-- A read of the raw stack is admissible when its continuation depends
only on the visible observations. This includes GetActiveScriptOrModule. -/
theorem contexts {k : ContextStack → Program α}
    (observes : ∀ s t, Agreement s t → k s = k t) (next : ∀ s, Stable (k s)) :
    Stable (Program.bind (Program.issue .contexts) k) := by
  intro δ h f out t agree steps
  rcases Conventions.question_iff.mp steps with ⟨_,s,head,tail⟩|⟨_,head,_⟩
  · obtain ⟨rfl,eq⟩ := issued head
    cases eq
    obtain ⟨same,replay⟩ := next _ agree tail
    rw [observes _ _ agree] at replay
    exact ⟨same,.step .contexts replay⟩
  · obtain ⟨_,bad⟩ := issued head
    contradiction

theorem current : Stable currentContext :=
  contexts (k := fun stack => required stack.head?)
    (fun _ _ eq => congrArg required eq.top) (fun _ => assertion _)

theorem active : Stable (do return getActiveScriptOrModule (← Program.issue .contexts)) :=
  contexts (k := fun stack => .done (getActiveScriptOrModule stack))
    (fun _ _ eq => congrArg Program.done eq.active) (fun _ => done _)

theorem globalObject : Stable (do return getGlobalObject (← currentContext)) :=
  current.bind (k := fun ctx => .done (getGlobalObject ctx)) (fun _ => done _)

/-- GetThisEnvironment follows environment records. In particular a
lexical function does not redirect the search to a caller stack frame. -/
theorem thisEnvironment : Stable getThisEnvironment := by
  intro δ h f out t agree steps
  obtain ⟨j,e,rfl,rfl,path⟩ := EnvironmentRecords.this_iff.mp steps
  exact ⟨rfl,EnvironmentRecords.this_iff.mpr ⟨j,e,rfl,rfl,currentThis agree path⟩⟩

theorem thisBinding (e : Environment) : Stable (getThisBinding e) := by
  cases e <;> first | exact done _ | exact assertion _ | skip
  rw [getThisBinding]
  split
  · exact result _
  · exact assertion _

theorem resolveThis : Stable resolveThisBinding := by
  unfold resolveThisBinding
  apply Stable.bind thisEnvironment
  intro pair
  exact thisBinding pair.2

theorem newTarget : Stable getNewTarget := by
  intro δ h f out t agree steps
  obtain ⟨j,env,path,rfl,rfl⟩ := new_target_iff.mp steps
  exact ⟨rfl,new_target_iff.mpr ⟨j,env,currentThis agree path,rfl,rfl⟩⟩

/-- A successful BindThisValue writes the underlying environment. A repeat
attempt fails with ReferenceError. Both effects are carried through. -/
theorem bindThis (i : EnvId) (v : Value) : Stable (bindThisValue i v) := by
  unfold bindThisValue
  apply Stable.bind (readRecord i)
  intro e
  cases e <;> try exact assertion _
  simp only
  split
  · apply Stable.bind (result _)
    intro x
    exact writeRecord _ _
  · exact assertion _

/-- The successful private reference preserves the exact Private Name
identity. A missing environment or failed assertion
continues to have no finite run. -/
theorem privateReference (base : Value) (name : JSString) :
    Stable (makePrivateReference base name) := by
  intro δ h f out t agree steps
  obtain ⟨ctx,env,p,head,slot,lookup,rfl,rfl⟩ := private_reference_iff.mp steps
  exact ⟨rfl,private_reference_iff.mpr ⟨ctx,env,p,agree.top.symm.trans head,slot,lookup,rfl,rfl⟩⟩

/-- Method declaration names use the immediate scope only, while
MakePrivateReference above may find a name in a parent scope. -/
theorem privateDeclaration (id : JSString) : Stable (MethodName.privateIdentifier id).evaluate := by
  rw [MethodName.evaluate]
  apply Stable.bind current
  intro ctx
  split
  · split
    · exact done _
    · exact assertion _
  · exact assertion _

/-- Brand checks after evaluation of the RHS perform only a private name
resolution and an object-slot read, without calling any property method. -/
theorem privateMembership (r : Realm) (name : JSString) (rhs : Evaluation)
    (arg : Stable (evalValue r rhs)) : Stable (privateIn r name rhs) := by
  unfold privateIn
  apply Stable.bind arg
  intro v
  apply Stable.bind (show Stable (requireObject v) from by cases v <;> exact finish _)
  intro obj
  apply Stable.bind current
  intro ctx
  apply Stable.bind (assertion _)
  intro env
  apply Stable.bind (assertion _)
  intro n
  apply Stable.bind (readObject obj)
  intro cell
  exact done _

end Stable
end Ecma262.Runtime.Tail.Resources
