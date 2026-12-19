module

public import Ecma262.Runtime.AsyncGeneratorAudit.Handlers
public import Ecma262.Runtime.AsyncGeneratorAudit.Realm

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


open PromiseAudit (Code)
open PromiseAudit.States (plain outcome)
open GeneratorFunctions (Family methodName)
variable {p yes no : ObjectId} {i : Nat} {reject : Bool}

/-- Public next, return and throw all run the request protocol in the
method's own realm even if invoked on a borrowed receiver. The observed
effect includes context restoration and externalization of thrown errors. -/
theorem public_request (layout : Family r h true) (op : GeneratorMethod)
    (recv : Value) (args : List Value) :
    ∃ fn, StandardObjects.own h (r.generatorProto true) (.str (methodName op)) =
      some (StandardObjects.Attributes.data {} (.object fn)) ∧
      ∀ f out, Runs dispatch h (call (.object fn) recv args) f out ↔
        ArrayPublic.observe r fn (requests dispatch r op recv (argument args 0)) h f out := by
  obtain ⟨fn,own,⟨_,live,owner,kind,yes,_⟩,_⟩ := layout.methods op
  have entry : Code r h fn (.generatorMethod true op) := ⟨_,live,kind,owner,yes⟩
  refine ⟨fn,own,fun _ _ => PromiseHandlers.invoke_code entry ?_⟩
  exact run_request op recv (argument args 0)

/-- A previously unhandled, settled intrinsic promise schedules one
callback with no result capability. The return request remains at the
front until the callback runs. -/
theorem settled_return (atG : At h g c s) (state : s.state = .drainingQueue)
    (head : s.queue = ⟨.returnValue,.object p,cap⟩ :: q)
    (installed : PromiseAudit.Installed r h i)
    (ready : h.objects p = some (plain r (outcome reject v)))
    (freeY : h.objects yes = none) (freeN : h.objects no = none) (ne : yes ≠ no) :
    let f := onPromise r h g p yes no (outcome reject v)
    let fn := if reject then no else yes
    let job : PromiseJob := .reaction ⟨none,reject,some ⟨fn,none⟩⟩ v
    Runs (ecmaDispatch initial opts) h (asyncGeneratorDrainQueue r g) f (.ok ()) ∧
    f.promiseJobs = h.promiseJobs ++ [⟨job,some r,getActiveScriptOrModule h.contexts⟩] ∧
    f.rejectionEvents = (if reject then h.rejectionEvents ++ [(p,true)] else h.rejectionEvents) ∧
    At f g c s ∧ Code r f fn (.generatorAwaitReturn g reject) ∧
    ∃ obj, f.objects p = some obj ∧ obj.promise = some ⟨outcome reject v,true⟩ := by
  obtain ⟨ran,remains,handled,a,b⟩ := await_promise (initial := initial) (opts := opts)
    atG state head installed ready freeY freeN ne
  refine ⟨ran,?_,?_,remains,?_,_,handled,?_⟩
  all_goals cases reject <;> first | rfl | exact a | exact b

end Ecma262.Runtime.AsyncGeneratorAudit
