module

public import Ecma262.Runtime.ObjectDescriptors.Write

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

def query (δ : Dispatch) (r : Realm) (target name : Value) : Effect Value :=
  followed (objectFor r target) fun o =>
  followed (convert δ r name) fun k => ownDescription δ r o k

def has (δ : Dispatch) (r : Realm) (target name : Value) : Effect Value :=
  followed (objectFor r target) fun o =>
  followed (convert δ r name) fun k =>
  followed (method δ o (.own k)) fun d => success (.boolean d.isSome)

theorem run_getOwnPropertyDescriptor (target name : Value) :
    run δ (ObjectFn.getOwnPropertyDescriptor r target name) = query δ r target name := by
  simp only [ObjectFn.getOwnPropertyDescriptor,query,Bind.bind,run_bind,run_object,
    ReflectAudit.key_step,run_description]

theorem run_hasOwn (target name : Value) :
    run δ (ObjectFn.hasOwn r target name) = has δ r target name := by
  simp only [ObjectFn.hasOwn,hasOwnProperty,has,Bind.bind,pure,run_bind,run_object,
    ReflectAudit.key_step,run_invoke,followed_assoc,run_done,followed_success]

/-- No call of [[Get]] on the described object. Every key, including a
symbol or a non-enumerable property, is visited. A descriptor that
disappears after [[OwnPropertyKeys]] yields undefined and is skipped. -/
def enumerate (δ : Dispatch) (r : Realm) (src dst : ObjectId) : List Key → Effect Value
  | [] => success (.object dst)
  | k :: ks => followed (ownDescription δ r src k) fun v =>
    if v ≠ .undefined then
      followed (put δ dst k v) fun _ => enumerate δ r src dst ks
    else enumerate δ r src dst ks

def all (δ : Dispatch) (r : Realm) (target : Value) : Effect Value :=
  followed (objectFor r target) fun o =>
  followed (method δ o .ownKeys) fun ks =>
  followed (fresh (some r.objectProto)) fun dst => enumerate δ r o dst ks

private def loop (r : Realm) (src dst : ObjectId) (ks : List Key) : Program Value := do
  for k in ks do
    let d ← descriptorObject r src k
    if d ≠ .undefined then createDataPropertyOrThrow dst k d
  return .object dst

private theorem run_loop (ks : List Key) :
    run δ (loop r o p ks) = enumerate δ r o p ks := by
  induction ks with
  | nil => exact run_done _
  | cons k ks ih =>
    unfold loop at *
    simp only [List.forIn_cons,Bind.bind,pure,Program.bind_assoc,run_bind,run_description,
      enumerate,run_done]
    apply congrArg (followed _)
    funext v
    split
    · simp only [run_bind,run_put,run_done,followed_assoc,followed_success]
      apply congrArg (followed _)
      funext u
      simpa only [Bind.bind,pure,run_bind,run_done] using ih
    · simpa only [Bind.bind,pure,run_bind,run_done,followed_success] using ih

theorem run_getOwnPropertyDescriptors (target : Value) :
    run δ (ObjectFn.getOwnPropertyDescriptors r target) = all δ r target := by
  change run δ (Program.bind (toObject r target) fun src =>
    Program.bind (invoke src .ownKeys) fun ks =>
    Program.bind (ordinaryObjectCreate (some r.objectProto)) fun dst => loop r src dst ks) = _
  simp only [all,run_bind,run_object,run_invoke,run_fresh,run_loop]

theorem has_key (o : ObjectId) (k : Key) :
    run δ (ObjectFn.hasOwn r (.object o) (keyValue k)) =
      followed (method δ o (.own k)) (fun d => success (.boolean d.isSome)) := by
  simp only [run_hasOwn,has,objectFor,normalized,followed_success]

theorem describe_key (o : ObjectId) (k : Key) :
    run δ (ObjectFn.getOwnPropertyDescriptor r (.object o) (keyValue k)) =
      ownDescription δ r o k := by
  simp only [run_getOwnPropertyDescriptor,query,objectFor,normalized,followed_success]

end Ecma262.Runtime.ObjectDescriptors
