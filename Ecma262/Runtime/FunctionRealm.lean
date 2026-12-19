module

public import Ecma262.Runtime.FunctionRealm.Jobs
public import Ecma262.Runtime.ProxyAudit.Revocation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionRealm
open HostLayer.Fields ProxyAudit
open CollectionConstructors (proxyCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h : Heap} {p f o t u target : ObjectId} {c fn : Cell}
local notation "dispatch" => ecmaDispatch caller opts host policy

private theorem unchanged (free : Fresh h p f o) (live : h.objects i = some x) :
    (result h r t u c p f o).objects i = some x := by
  have apart {j} (miss : h.objects j = none) : i ≠ j := by
    rintro rfl; rw [live] at miss; cases miss
  simp only [result,publish,Heap.get_other _ _ _ _ (apart free.obj),
    Heap.get_other _ _ _ _ (apart free.fn),Heap.get_other _ _ _ _ (apart free.proxy),live]

def record (p : ObjectId) (data : Option Nat) : PromiseReaction :=
  ⟨none,false,some ⟨p,data⟩⟩

def twice (r : Realm) (x y : Value) (t u p f : ObjectId) (data : Option Nat) : Program Unit := do
  let _ ← proxyRevocable r (.object t) (.object u)
  enqueueReaction r (record p data) x
  let _ ← call (.object f) .undefined []
  enqueueReaction r (record p data) y

/-- Create a revocable proxy around a bound function, enqueue it, call
the actual revoker and enqueue the same callback again. The first
queue entry retains its original realm. The second falls back to the
current realm. No handler trap or host callback is run to find either. -/
theorem posts_across_revocation (live : h.objects t = some c)
    (bound : c.flavor = .bound target recv args) (empty : c.realm = none) (canCall : c.callable)
    (atTarget : h.objects target = some fn) (realm : fn.realm = some owner)
    (free : Fresh h p f o) (u : ObjectId) (x y : Value) (data : Option Nat) :
    let made := result h r t u c p f o
    let a := posted made (.reaction (record p data) x) (some owner)
    let b := cleared a f p (revoker r p) (proxyCell t u c)
    let last := posted b (.reaction (record p data) y) (some r)
    Runs dispatch h (twice r x y t u p f data) last (.ok ()) ∧
    (last.objects p).any Cell.callable = true ∧
    last.promiseJobs = h.promiseJobs ++
      [⟨.reaction (record p data) x,some owner,getActiveScriptOrModule h.contexts⟩,
       ⟨.reaction (record p data) y,some r,getActiveScriptOrModule h.contexts⟩] := by
  intro made a b last
  have start : Runs dispatch h (proxyRevocable r (.object t) (.object u)) made (.ok (.object o)) :=
    creation.mpr ⟨_,_,_,_,_,_,rfl,rfl,live,free,rfl,rfl⟩
  have atP : made.objects p = some (proxyCell t u c) := by
    simp only [made,result,publish,Heap.get_other _ _ _ _ free.op.symm,
      Heap.get_other _ _ _ _ free.fp.symm,Heap.get_set]
  have atF : made.objects f = some (revoker r p) := by
    simp only [made,result,publish,Heap.get_other _ _ _ _ free.ofn.symm,Heap.get_set]
  have before : Lookup r made p (.ok owner) :=
    .forward atP rfl (.forward (unchanged free live) (by simp [inspect,empty,bound])
      (.owner (unchanged free atTarget) (by simp [inspect,realm])))
  have firstJob : Runs dispatch made (enqueueReaction r (record p data) x) a (.ok ()) :=
    reaction (cb := ⟨p,data⟩) (job_iff.mpr ⟨rfl,_,before,rfl⟩)
  have revoke : Runs dispatch a (call (.object f) .undefined []) b (.ok .undefined) :=
    (first_call (h := a) atF rfl rfl rfl atP free.fp .undefined []).run
  have nowP : b.objects p = some {proxyCell t u c with flavor := .proxy none} := Heap.get_set ..
  have after : Lookup r b p (.error (.fault .typeError)) := .revoked nowP rfl
  have secondJob : Runs dispatch b (enqueueReaction r (record p data) y) last (.ok ()) :=
    reaction (cb := ⟨p,data⟩) (job_iff.mpr ⟨rfl,_,after,rfl⟩)
  refine ⟨start.bind_normal (firstJob.bind_normal (revoke.bind_normal secondJob)),?_,?_⟩
  · change (b.objects p).any Cell.callable = true
    rw [nowP]; exact canCall
  · change (h.promiseJobs ++ [_]) ++ [_] = _
    rw [List.append_assoc]
    rfl

end Ecma262.Runtime.FunctionRealm
