module

public import Ecma262.Runtime.PromiseElements.Products

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open ReferenceRecords PromiseAudit StandardObjects
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2200
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h f : Heap} {o : ObjectId} {cap : PromiseCapability} {kind : Combinator}
    {results called : RecordId} {index : Nat} {op : PromiseClosure} {pair : ObjectId × ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

private def initializeFn (o : ObjectId) : Program ObjectId := do
  setFunctionLength o (Number.ofInt 1)
  setFunctionName o (.inl (.str JSString.empty))
  return o

private theorem initialized (r : Realm) (h : Heap) (o : ObjectId) (op : PromiseClosure) :
    let c := builtinCell r (.promiseClosure op) (some r.functionProto)
    Exact dispatch (h.set o c) (initializeFn o) (close h r o op 1) o := by
  intro c
  let a := {c with base := c.base.put lengthKey (metadata (.number (.ofInt 1)))}
  let b := {a with initialName := some JSString.empty}
  let x := h.set o c
  let y := x.set o a
  let z := y.set o b
  have one : x.objects o = some c := Heap.get_set ..
  have two : y.objects o = some a := Heap.get_set ..
  have three : z.objects o = some b := Heap.get_set ..
  have length : Exact dispatch x (setFunctionLength o (.ofInt 1)) y () := by
    apply Exact.define
    intro last out
    rw [StringInstances.invoke_iff one (p := saveChange o c (true,a.base)) rfl,
      ArrayInstances.save_iff one]
    rfl
  have name : Exact dispatch z (definePropertyOrThrow o (key "name")
      ⟨.data (some (.string JSString.empty)) (some false),some false,some true⟩)
      (close h r o op 1) () := by
    apply Exact.define
    intro last out
    rw [StringInstances.invoke_iff three (p := saveChange o b (true,(closure r op 1).base)) rfl,
      ArrayInstances.save_iff three]
    rfl
  intro last out
  simp only [initializeFn,Bind.bind]
  rw [ProxyAudit.exact_bind length]
  have step : Exact dispatch y (setFunctionName o (.inl (.str JSString.empty))) (close h r o op 1) () := by
    intro endHeap reply
    change Runs _ _ (Program.bind (read o) _) _ _ ↔ _
    rw [CollectionKeys.Methods.read_at two]
    change Runs dispatch y (Program.bind (write o b) (fun _ =>
      definePropertyOrThrow o (key "name")
      ⟨.data (some (.string JSString.empty)) (some false),some false,some true⟩)) _ _ ↔ _
    rw [ProxyAudit.exact_bind (ProxyAudit.write_exact two b)]
    exact name _ _
  rw [ProxyAudit.exact_bind step]
  exact ArrayInstances.done_iff

def make (r : Realm) (op : PromiseClosure) : Effect ObjectId := fun h f out =>
  ∃ o, h.objects o = none ∧ f = close h r o op 1 ∧ out = .ok o

/-- Every execution of the one-argument CreateBuiltinFunction call,
including name and length definition, is determined by its fresh identity. -/
theorem run_make :
    run dispatch (createPromiseClosure r op 1) = make r op := by
  change run dispatch (Program.bind
    (alloc (builtinCell r (.promiseClosure op) (some r.functionProto))) initializeFn) = _
  rw [run_bind,run_alloc]
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,o,⟨_,free,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,free,(initialized (initial := initial) (opts := opts) (host := host)
      (policy := policy) r h o op _ _).mp more⟩
  · rintro ⟨o,free,rfl,rfl⟩
    exact .inl ⟨_,o,⟨o,free,rfl,rfl⟩,(initialized _ _ _ _).run⟩

def built (r : Realm) (kind : Combinator) (cap : PromiseCapability) (results : RecordId)
    (index : Nat) : Effect (ObjectId × ObjectId) :=
  followed (fresh (.called false)) fun id =>
  let fn := fun reject => make r (.element kind cap results id index reject)
  match kind with
  | .all => followed (fn false) fun yes => success (yes,cap.reject)
  | .any => followed (fn true) fun no => success (cap.resolve,no)
  | .allSettled => followed (fn false) fun yes => followed (fn true) fun no => success (yes,no)
  | .race => unavailable

theorem exact_callbacks :
    callbacks dispatch r kind cap results index = built r kind cap results index := by
  cases kind <;> simp only [callbacks,built,run_make]

end Ecma262.Runtime.PromiseElements
