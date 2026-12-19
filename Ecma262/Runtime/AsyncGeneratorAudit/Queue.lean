module

public import Ecma262.Runtime.AsyncGenerator
public import Ecma262.Runtime.DateAudit.Effects
public import Ecma262.Runtime.ProxyAudit.Revocation
public import Ecma262.Runtime.EnumerationAudit.Results
public import Ecma262.Runtime.PromiseAudit.Resolution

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

structure At (h : Heap) (g : ObjectId) (c : Cell) (s : GeneratorSlots) : Prop where
  live : h.objects g = some c
  slots : c.generatorSlots = some s

def store (h : Heap) (g : ObjectId) (c : Cell) (s : GeneratorSlots) :=
  h.set g {c with generatorSlots := some s}

theorem stored (h : Heap) (g : ObjectId) (c : Cell) (s : GeneratorSlots) :
    At (store h g c s) g {c with generatorSlots := some s} s :=
  ⟨Heap.get_set ..,rfl⟩

theorem At.unique (here : At h g c s) (there : At h g c' s') : c = c' ∧ s = s' := by
  have eq := Option.some.inj (here.live.symm.trans there.live)
  subst c'
  exact ⟨rfl,Option.some.inj (here.slots.symm.trans there.slots)⟩

theorem slots_iff : Runs δ h (generatorSlots g) f out ↔
    ∃ c s, At h g c s ∧ f = h ∧ out = .ok s := by
  change run _ _ _ _ _ ↔ _
  simp only [generatorSlots,Bind.bind,run_bind,run_read,DateAudit.run_extract,followed,
    objectSlot,DateAudit.extract,reduceCtorEq,false_and,and_false,exists_false,or_false]
  constructor
  · rintro ⟨_,_,⟨c,live,rfl,eq⟩,s,slots,rfl,result⟩
    cases eq
    exact ⟨_,_,⟨live,slots⟩,rfl,result⟩
  · rintro ⟨c,s,atG,rfl,rfl⟩
    exact ⟨_,c,⟨c,atG.live,rfl,rfl⟩,s,atG.slots,rfl,rfl⟩

theorem At.get (atG : At h g c s) :
    TemplateAudit.Exact δ h (generatorSlots g) h s := by
  intro f out
  rw [slots_iff]
  constructor
  · rintro ⟨_,_,other,rest⟩
    cases (atG.unique other).2
    exact rest
  · exact fun rest => ⟨c,s,atG,rest⟩

theorem At.update (atG : At h g c s) (change : GeneratorSlots → GeneratorSlots) :
    TemplateAudit.Exact δ h (updateGenerator g change) (store h g c (change s)) () := by
  intro f out
  simp only [updateGenerator,Bind.bind,CollectionKeys.Methods.read_at atG.live,atG.slots]
  change run _ _ _ _ _ ↔ _
  rw [run_bind,DateAudit.run_extract,DateAudit.extracted]
  simp [run_write,writeSlot,atG.live,store]

theorem At.enqueue (atG : At h g c s) (op : GeneratorMethod) (v : Value)
    (cap : PromiseCapability) :
    TemplateAudit.Exact δ h (asyncGeneratorEnqueue g op v cap)
      (store h g c {s with queue := s.queue ++ [⟨op,v,cap⟩]}) () :=
  atG.update _

theorem At.setState (atG : At h g c s) (state : GeneratorState) :
    TemplateAudit.Exact δ h (setGeneratorState g state) (store h g c {s with state}) () :=
  atG.update _

theorem required_some (x : α) : TemplateAudit.Exact δ h (required (some x)) h x := by
  intro f out
  change run _ _ _ _ _ ↔ _
  rw [DateAudit.run_extract]
  simp [DateAudit.extract]

theorem At.complete (atG : At h g c s) (head : s.queue = req :: q)
    (result : Except Value Value) (done : Bool) (realm : Option Realm) :
    Runs δ h (asyncGeneratorCompleteStep r g result done realm) f out ↔
    Runs δ (store h g c {s with queue := q})
      (completeGeneratorRequest r req.capability result done realm) f out := by
  simp only [asyncGeneratorCompleteStep,Bind.bind,ProxyAudit.exact_bind atG.get,head,
    List.head?_cons,ProxyAudit.exact_bind (required_some _),
    ProxyAudit.exact_bind (atG.update _),List.tail_cons]


/-- The resolver's user code observes the *shortened* queue. On success
it receives a fresh iterator result in the current realm. Reject is
called with the original reason and no additional allocation. -/
def settle (δ : Dispatch) (r : Realm) (cap : PromiseCapability)
    (result : Except Value Value) (done : Bool) : Effect Unit :=
  match result with
  | .error e => followed (dispatchCall δ (.object cap.reject) .undefined [e]) fun _ => success ()
  | .ok x => fun h f out => ∃ id, h.objects id = none ∧
    followed (dispatchCall δ (.object cap.resolve) .undefined [.object id])
      (fun _ => success ()) (Enumeration.publish r h id x done) f out

theorem run_settle (ord : Enumeration.ResultMethods δ) (result : Except Value Value)
    (done : Bool) :
    run δ (completeGeneratorRequest r cap result done none) = settle δ r cap result done := by
  cases result with
  | error e =>
    simp only [completeGeneratorRequest,Bind.bind,pure,run_bind,run_call,run_done,settle]
  | ok x =>
    simp only [completeGeneratorRequest,Bind.bind,pure,run_bind,run_call,run_done,settle]
    funext h f out
    apply propext
    rw [followed]
    simp only [run,Enumeration.create_iff ord,reduceCtorEq,and_false,exists_false,
      false_and,or_false]
    constructor
    · rintro ⟨m,i,⟨id,free,rfl,eq⟩,tail⟩
      cases eq
      exact ⟨_,free,tail⟩
    · rintro ⟨id,free,tail⟩
      exact ⟨_,id,⟨id,free,rfl,rfl⟩,tail⟩

theorem At.settled (atG : At h g c s) (head : s.queue = req :: q)
    (result : Except Value Value) (done : Bool) :
    Runs dispatch h (asyncGeneratorCompleteStep r g result done) f out ↔
    settle dispatch r req.capability result done (store h g c {s with queue := q}) f out := by
  rw [atG.complete head]
  change run _ _ _ _ _ ↔ _
  rw [run_settle (fun _ _ _ _ _ => rfl)]

theorem At.none_left (atG : At h g c s) (empty : s.queue = [])
    (result : Except Value Value) (done : Bool) (realm : Option Realm) :
    ¬ Runs δ h (asyncGeneratorCompleteStep r g result done realm) f out := by
  simp only [asyncGeneratorCompleteStep,Bind.bind,ProxyAudit.exact_bind atG.get,empty,List.head?_nil]
  rw [Conventions.question_iff]
  simp [EnvironmentRecords.no_required]

end Ecma262.Runtime.AsyncGeneratorAudit
