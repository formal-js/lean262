module

public import Ecma262.Runtime.DestructuringAudit.Array
public import Ecma262.Runtime.Parameters

@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open ReferenceRecords
open DestructuringAudit (element restElement run_element run_restElement)
open ArgumentAudit (followed_assoc)

variable {δ : Dispatch} {r : Realm} {strict duplicates : Bool} {id : EnvId}
  {env : Option EnvId} {it : IteratorRecord} {h final : Heap} {ps : List Parameter}

/-- The iterator is internal. Its next method is the intrinsic, without
a user-observable property lookup on the generator or its prototype. -/
def arguments (δ : Dispatch) (r : Realm) (args : List Value) : Effect IteratorRecord :=
  followed (run δ (createIteratorFromClosure (listIteratorBody r args) none r.iteratorProto))
    fun g => success ⟨g,.object r.generatorNext,false⟩

theorem run_arguments (args : List Value) :
    run δ (createListIteratorRecord r args) = arguments δ r args := by
  simp only [arguments,createListIteratorRecord,Bind.bind,pure,run_bind,run_done]

def action (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (it : IteratorRecord) (p : Parameter) : Effect (IteratorRecord.Reply Unit) :=
  if p.isRest then restElement δ r strict env it (p.target.denote r)
  else element δ r strict env it ((IR.PatElement.mk p.target p.initializer).denote r)

theorem run_action (it : IteratorRecord) (p : Parameter) :
    run δ (initializeParameter r env strict it p) = action δ r strict env it p := by
  unfold initializeParameter action
  split
  · exact run_restElement _ _
  · exact run_element _ _

def initializeList (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId) :
    List Parameter → IteratorRecord → Effect Unit
  | [],_ => success ()
  | p :: ps,it =>
    followed (action δ r strict env it p) fun
      | (_,.error err) => fun before after out => after = before ∧ out = .error err
      | (next,.ok ()) => initializeList δ r strict env ps next

def walk (r : Realm) (strict : Bool) (env : Option EnvId)
    (ps : List Parameter) (start : IteratorRecord) : Program Unit := do
  let mut it := start
  for p in ps do
    let (next,reply) ← initializeParameter r env strict it p
    if let .error e := reply then return ← .fail e
    it := next

theorem run_walk (ps : List Parameter) (start : IteratorRecord) :
    run δ (walk r strict env ps start) = initializeList δ r strict env ps start := by
  induction ps generalizing start with
  | nil => exact run_done _
  | cons p ps ih =>
    simp only [walk,List.forIn_cons,Bind.bind,Program.bind_assoc,initializeList]
    rw [run_bind,run_action]
    congr 1
    funext reply
    rcases reply with ⟨next,err|_⟩
    · funext h final out
      exact propext EnvironmentRecords.finish_iff
    · exact ih next

/-- The outer list iterator is never closed on an abrupt initializer.
Inner destructuring patterns retain their own close behavior. -/
theorem run_binding (args : List Value) :
    run δ (bindParameters r ps args id duplicates strict) =
      followed (arguments δ r args)
        (initializeList δ r strict (if duplicates then none else some id) ps) := by
  change run δ (Program.bind (createListIteratorRecord r args)
    (walk r strict (if duplicates then none else some id) ps)) = _
  simp only [run_bind,run_walk,run_arguments]

theorem stop (failed : action δ r strict env it p h final (.ok (last,.error err))) :
    initializeList δ r strict env (p :: ps) it h final (.error err) :=
  .inl ⟨_,_,failed,rfl,rfl⟩

theorem continue_binding (bound : action δ r strict env it p h mid (.ok (next,.ok ())))
    (more : initializeList δ r strict env ps next mid final out) :
    initializeList δ r strict env (p :: ps) it h final out :=
  .inl ⟨_,_,bound,more⟩

end Ecma262.Runtime.ParameterAudit
