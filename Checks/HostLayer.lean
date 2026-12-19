import Ecma262.Runtime.HostLayer.Initialization
import Ecma262.Runtime.HostLayer.Callbacks
import Ecma262.Runtime.HostLayer.Permission
import Ecma262.Runtime.Runner.Core

namespace Checks.HostLayer
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Runner
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def responding (out : Outcome Unit) : Dispatch where
  host := {
    ensureCompile := fun _ => .endWith out
    ensure := fun _ => .endWith out
    allows := fun _ => out.isOk }
  body := fun _ _ _ _ => none

def bad := responding (.error (.returned .undefined))
def exotic (base : Ordinary) := empty.set ⟨0⟩ {base,flavor := .hostExotic}

variable (req : Compilation) (base : Ordinary)

example (h : Heap) : evaluate bad 5 {} h (Program.issue (.ensureCompile req)) =
    .error "invalid completion from HostEnsureCanCompileStrings" := by rfl

example : evaluate bad 5 {} (exotic base) (hostEnsureCanAddPrivateElement ⟨0⟩) =
    .error "invalid completion from HostEnsureCanAddPrivateElement" := by rfl

example (h : Heap) :
    Segment.read bad (noFrames bad) (evaluate bad 5) 5 {} h (Program.issue (.ensureCompile req)) =
      .error "invalid completion from HostEnsureCanCompileStrings" := by rfl

example : Segment.read bad (noFrames bad) (evaluate bad 5) 5 {} (exotic base)
    (hostEnsureCanAddPrivateElement ⟨0⟩) =
      .error "invalid completion from HostEnsureCanAddPrivateElement" := by rfl

example (e : Value) (h : Heap) : Runs (responding (.error (.thrown e))) h
    (Program.issue (.ensureCompile req)) h (.error (.thrown e)) :=
  .step (.ensureCompile .done rfl) .done

example (e : Value) : Runs (responding (.error (.thrown e))) (exotic base)
    (hostEnsureCanAddPrivateElement ⟨0⟩) (exotic base) (.error (.thrown e)) := by
  apply (Runtime.HostLayer.private_iff (show (exotic base).objects ⟨0⟩ =
    some {base,flavor := .hostExotic} from rfl)).mpr
  exact ⟨.done,rfl,rfl⟩

example (h f : Heap) (out : Outcome Unit) :
    ¬ Runs bad h (Program.issue (.ensureCompile req)) f out := by
  intro run
  obtain ⟨exec,ok⟩ := Runtime.HostLayer.compile_iff.mp run
  cases exec
  contradiction

example (f : Heap) (out : Outcome Unit) : ¬ Runs bad (exotic base)
    (hostEnsureCanAddPrivateElement ⟨0⟩) f out := by
  intro run
  have proof := (Runtime.HostLayer.private_iff (show (exotic base).objects ⟨0⟩ =
    some {base,flavor := .hostExotic} from rfl)).mp run
  have exec := proof.1
  have ok := proof.2.2
  cases exec
  contradiction


open Ecma262.Runtime.HostLayer

def selectThis (o : ObjectId) : RealmHooks := {createThis := some fun _ => pure o}
def selectGlobal (c : Cell) : RealmHooks :=
  {createGlobal := some fun r => Program.issue (.newIntrinsic r.globalObject c)}

variable {δ : Dispatch} {r : Realm} {h f : Heap} {o : ObjectId} {c : Cell}

example (missing : h.objects o = none) (result : Outcome ObjectId) :
    ¬Runs δ h ((selectThis o).makeThis r) f result := by
  intro run
  have choice := this_iff.mp run
  unfold Chosen selectThis at choice
  obtain ⟨action,_,live⟩ := choice
  cases action
  obtain ⟨_,found⟩ := live o rfl
  rw [found] at missing
  contradiction

example (live : h.objects o = some c) :
    Runs δ h ((selectThis o).makeThis r) h (.ok o) := by
  apply this_iff.mpr
  refine ⟨.done,rfl,?_⟩
  intro _ eq; cases eq
  exact ⟨_,live⟩

example (r : Realm) : evaluate bad 5 {} empty ((selectThis ⟨0⟩).makeThis r) =
    .error "missing object 0" := by rfl

example (fresh : h.objects r.globalObject = none) (good : validGlobal c = true) :
    Runs δ h ((selectGlobal c).makeGlobal r) (h.set r.globalObject c) (.ok ()) :=
  global_iff.mpr ⟨.step (.intrinsic fresh) .done,rfl,fun _ => ⟨_,Heap.get_set _ _ _,good⟩⟩

example (result : Outcome Unit) (notGlobal : validGlobal c = false) :
    ¬ Runs δ h ((selectGlobal c).makeGlobal r) f result := by
  intro run
  have made := global_iff.mp run
  unfold Created selectGlobal at made
  obtain ⟨action,_,ok⟩ := made
  obtain ⟨_,rfl,rfl⟩ := startup (issue_iff.mp action)
  obtain ⟨cell,seen,good⟩ := ok rfl
  rw [Heap.get_set] at seen
  cases seen
  rw [notGlobal] at good
  contradiction

example (v : Value) (result : Outcome Unit) :
    ¬ Runs δ h (checked (Program.fail (.returned v))) f result := by
  intro run
  obtain ⟨exec,valid⟩ := checked_iff.mp run
  cases exec
  contradiction

example (v : Value) : Runs δ h (checked (Program.fail (α := Unit) (.thrown v))) h
    (.error (.thrown v)) := checked_iff.mpr ⟨.done,rfl⟩

end Checks.HostLayer
