module

public import Ecma262.Runtime.AsyncGeneratorAudit.Queue
public import Ecma262.Runtime.HostLayer.Rejections.Registration

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncGeneratorAudit
open ReferenceRecords
open AsyncGenerator (Phase)
open ArgumentAudit (followed_assoc)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {δ : Dispatch} {r initial : Realm} {h m f : Heap} {g id : ObjectId}
  {c : Cell} {s : GeneratorSlots} {op : GeneratorMethod} {v : Value}
  {cap : PromiseCapability} {q : List GeneratorRequest} {req : GeneratorRequest}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

open StandardObjects (builtFunction initialized metadata)
open TemplateAudit (Exact)
open HostLayer.Rejections (Registration then_iff)
open ArgumentAudit (inspect run_inspect)

def handler (r : Realm) (g : ObjectId) (reject : Bool) :=
  builtFunction r (.generatorAwaitReturn g reject) r.functionProto 1 JSString.empty JSString.empty

def attach (r : Realm) (g : ObjectId) (reject : Bool) (h : Heap) (id : ObjectId) :=
  initialized h r id (.generatorAwaitReturn g reject) r.functionProto 1 JSString.empty JSString.empty

theorem attached (r : Realm) (g : ObjectId) (reject : Bool) (h : Heap) (id : ObjectId) :
    (attach r g reject h id).objects id = some (handler r g reject) := Heap.get_set ..

theorem elsewhere (r : Realm) (g : ObjectId) (reject : Bool) (h : Heap) (id other : ObjectId)
    (ne : other ≠ id) : (attach r g reject h id).objects other = h.objects other := by
  simp only [attach,initialized,Heap.get_other _ _ _ _ ne]

private def nameHandler (id : ObjectId) : Program ObjectId := do
  setFunctionLength id (.ofInt 1)
  setFunctionName id (.inl (.str JSString.empty))
  return id

private theorem name_exact (reject : Bool) :
    let a := builtinCell r (.generatorAwaitReturn g reject) (some r.functionProto)
    Exact dispatch (h.set id a) (nameHandler id) (attach r g reject h id) id := by
  intro a
  let b := {a with base := a.base.put lengthKey (metadata (.number (.ofInt 1)))}
  let named := {b with initialName := some JSString.empty}
  let h₁ := h.set id a
  let h₂ := h₁.set id b
  let h₃ := h₂.set id named
  have len : Exact dispatch h₁ (setFunctionLength id (.ofInt 1)) h₂ () := by
    apply Exact.define
    intro last out
    rw [StringInstances.invoke_iff (Heap.get_set h id a) (p := saveChange id a (true,b.base)) rfl,
      ArrayInstances.save_iff (Heap.get_set ..)]
    rfl
  have namedKey : Exact dispatch h₃ (definePropertyOrThrow id (key "name")
      ⟨.data (some (.string JSString.empty)) (some false),some false,some true⟩)
      (attach r g reject h id) () := by
    apply Exact.define
    intro last out
    rw [StringInstances.invoke_iff (Heap.get_set h₂ id named)
      (p := saveChange id named (true,(handler r g reject).base)) rfl,
      ArrayInstances.save_iff (Heap.get_set ..)]
    rfl
  apply Exact.bind len
  apply Exact.bind
  · change Exact dispatch h₂ (Program.bind (read id) _) _ ()
    intro last out
    rw [CollectionKeys.Methods.read_at (Heap.get_set h₁ id b)]
    change Runs dispatch h₂ (Program.bind (write id named) (fun _ =>
      definePropertyOrThrow id (key "name")
        ⟨.data (some (.string JSString.empty)) (some false),some false,some true⟩)) _ _ ↔ _
    rw [ProxyAudit.exact_bind (ProxyAudit.write_exact (Heap.get_set h₁ id b) named)]
    exact namedKey _ _
  · exact Exact.done _ _ _

def make (r : Realm) (g : ObjectId) (reject : Bool) : Effect ObjectId :=
  fun h f out => ∃ id, h.objects id = none ∧ f = attach r g reject h id ∧ out = .ok id

theorem run_make (reject : Bool) :
    run dispatch (createBuiltinFunction r (.generatorAwaitReturn g reject) 1 (.str JSString.empty)) =
      make r g reject := by
  change run dispatch (Program.bind
    (alloc (builtinCell r (.generatorAwaitReturn g reject) (some r.functionProto))) nameHandler) = _
  rw [run_bind,run_alloc]
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,id,⟨_,free,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,free,(name_exact (r := r) (h := h) (g := g) (id := id)
      (initial := initial) (opts := opts) (host := host) (policy := policy) reject _ _).mp more⟩
  · rintro ⟨id,free,rfl,rfl⟩
    exact .inl ⟨_,id,⟨id,free,rfl,rfl⟩,(name_exact reject).run⟩


abbrev Result := Phase ⊕ Unit

def both (h : Heap) (r : Realm) (g yes no : ObjectId) :=
  attach r g true (attach r g false h yes) no

/-- PromiseResolve succeeded. The two fresh built-ins capture this
generator. Registration uses no result capability. -/
def subscribe (δ : Dispatch) (r : Realm) (g promise : ObjectId) : Effect Result :=
  fun h f out => ∃ yes no, h.objects yes = none ∧ h.objects no = none ∧ yes ≠ no ∧
    Registration δ r (both h r g yes no) f promise (.object yes) (.object no) none .undefined ∧
    out = .ok (.inr ())

theorem handlers {yes no : ObjectId} (ne : yes ≠ no) :
    let installed := both h r g yes no
    WeakConstructors.Entry r installed yes (.generatorAwaitReturn g false) JSString.empty 1 false ∧
    WeakConstructors.Entry r installed no (.generatorAwaitReturn g true) JSString.empty 1 false := by
  intro installed
  have first : installed.objects yes = some (handler r g false) :=
    (elsewhere _ _ _ _ _ _ ne).trans (attached ..)
  exact ⟨⟨_,first,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨_,attached ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem setup (promise : ObjectId) :
    (followed (make r g false) fun yes =>
      followed (make r g true) fun no =>
      followed (run δ (performPromiseThen r promise (.object yes) (.object no))) fun _ =>
        success (Sum.inr ())) = subscribe δ r g promise := by
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,yes,⟨_,fresh,rfl,eq⟩,second⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    rcases second with ⟨_,no,⟨_,free,rfl,eq⟩,last⟩|⟨_,⟨_,_,_,eq⟩,_⟩ <;> cases eq
    have ne : yes ≠ no := by rintro rfl; rw [attached] at free; contradiction
    rw [elsewhere _ _ _ _ _ _ ne.symm] at free
    rcases last with ⟨_,_,step,rfl,rfl⟩|⟨_,step,_⟩
    · exact ⟨_,_,fresh,free,ne,(then_iff.mp step).2,rfl⟩
    · cases (then_iff.mp step).1
  · rintro ⟨yes,no,fresh,free,ne,registration,rfl⟩
    have vacant := (elsewhere r g false h yes no ne.symm).trans free
    exact .inl ⟨_,yes,⟨_,fresh,rfl,rfl⟩,.inl ⟨_,no,⟨_,vacant,rfl,rfl⟩,
      .inl ⟨_,.undefined,then_iff.mpr ⟨rfl,registration⟩,rfl,rfl⟩⟩⟩

def pop (δ : Dispatch) (r : Realm) (g : ObjectId) (result : Except Value Value) :
    Effect Unit := fun h f out => ∃ c s req q, At h g c s ∧ s.queue = req :: q ∧
      settle δ r req.capability result true (store h g c {s with queue := q}) f out

theorem run_pop (result : Except Value Value) :
    run dispatch (asyncGeneratorCompleteStep r g result true) = pop dispatch r g result := by
  funext h f out
  apply propext
  constructor
  · intro ran
    have exists₀ : ∃ c s, At h g c s := by
      unfold run asyncGeneratorCompleteStep at ran
      obtain ⟨_,_,start,_⟩ := Conventions.steps_iff.mp ran
      obtain ⟨_,_,atG,_⟩ := slots_iff.mp start
      exact ⟨_,_,atG⟩
    obtain ⟨c,s,atG⟩ := exists₀
    cases head : s.queue with
    | nil => exact False.elim (atG.none_left head _ _ _ ran)
    | cons req q => exact ⟨c,s,req,q,atG,head,(atG.settled head _ _).mp ran⟩
  · rintro ⟨_,_,_,_,atG,head,step⟩
    exact (atG.settled head _ _).mpr step

def waiting (δ : Dispatch) (r : Realm) (g : ObjectId) (v : Value) : Effect Result :=
  inspect (PromiseAudit.promise δ r r.promiseConstructor v) fun
  | .ok promise => subscribe δ r g promise
  | .error err => followed (run δ (thrownValue r err)) fun reason =>
    followed (pop δ r g (.error reason)) fun _ => success (.inl .drain)

theorem run_await (v : Value) :
    run dispatch (AsyncGenerator.awaitReturnStep r g v) = waiting dispatch r g v := by
  simp only [AsyncGenerator.awaitReturnStep,waiting,Bind.bind,run_inspect,PromiseAudit.run_promise]
  apply congrArg (inspect _)
  funext report
  cases report with
  | ok p => simp only [pure,run_bind,run_make,run_done,setup]
  | error e => simp only [pure,run_bind,run_pop,run_done]

end Ecma262.Runtime.AsyncGeneratorAudit
