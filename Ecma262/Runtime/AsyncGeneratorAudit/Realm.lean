module

public import Ecma262.Runtime.AsyncGeneratorAudit.Queue
public import Ecma262.Runtime.LoopAudit.Environment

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


variable {ctx : ExecutionContext} {stack : ContextStack} {other : Realm}

private theorem snapshot (active : h.contexts = ctx :: stack) :
    TemplateAudit.Exact δ h (Program.issue .contexts) h (ctx :: stack) := by
  intro f out
  constructor
  · intro step
    cases step with
    | step read done =>
      cases done
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence read
      exact ⟨rfl,congrArg _ active⟩
  · rintro ⟨rfl,rfl⟩
    rw [←active]
    exact .step .contexts .done

private theorem switchTop (h : Heap) (ctx : ExecutionContext) :
    TemplateAudit.Exact δ h (Program.issue (.replaceTop ctx))
      {h with contexts := ctx :: h.contexts.tail} () := by
  intro f out
  change run _ _ _ _ _ ↔ _
  rw [LoopAudit.run_replaceTop]

theorem realm_effect (ord : Enumeration.ResultMethods δ) (active : h.contexts = ctx :: stack)
    (result : Except Value Value) (done : Bool) :
    Runs δ h (completeGeneratorRequest r cap result done (some other)) f out ↔
      Runs δ h (completeGeneratorRequest other cap result done none) f out := by
  cases result with
  | error => rfl
  | ok x =>
    simp only [completeGeneratorRequest,Bind.bind,ProxyAudit.exact_bind (snapshot active),
      ProxyAudit.exact_bind (switchTop _ _)]
    rw [Conventions.question_iff,Conventions.question_iff]
    simp only [Enumeration.create_iff ord,reduceCtorEq,and_false,exists_false,false_and,or_false,
      ProxyAudit.exact_bind (switchTop _ _)]
    have restore (obj : ObjectId) :
        {Enumeration.publish other h obj x done with contexts := ctx :: h.contexts.tail} =
          Enumeration.publish other h obj x done := by rw [active,List.tail_cons,← active]; rfl
    constructor
    · rintro ⟨_,obj,⟨id,free,rfl,eq⟩,tail⟩
      cases eq
      refine ⟨_,obj,⟨obj,free,rfl,rfl⟩,?_⟩
      rw [←restore obj]
      exact tail
    · rintro ⟨_,obj,⟨id,free,rfl,eq⟩,tail⟩
      cases eq
      refine ⟨_,obj,⟨obj,free,rfl,rfl⟩,?_⟩
      rw [←restore obj] at tail
      exact tail


/-- In the optional-realm case, iterator results come from that realm,
but the resolving function already sees the caller's restored realm.
Rejection never performs the temporary switch. -/
theorem At.settled_other (atG : At h g c s) (head : s.queue = req :: q)
    (active : h.contexts = ctx :: stack) (result : Except Value Value) (done : Bool) :
    Runs dispatch h (asyncGeneratorCompleteStep r g result done (some other)) f out ↔
    settle dispatch other req.capability result done (store h g c {s with queue := q}) f out := by
  have ord : Enumeration.ResultMethods dispatch := fun _ _ _ _ _ => rfl
  have still : (store h g c {s with queue := q}).contexts = ctx :: stack := active
  rw [atG.complete head,realm_effect ord still]
  change run _ _ _ _ _ ↔ _
  rw [run_settle ord]

end Ecma262.Runtime.AsyncGeneratorAudit
