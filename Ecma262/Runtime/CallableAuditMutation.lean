module

public import Ecma262.Runtime.CallableAuditDelete

@[expose] public section

namespace Ecma262.Runtime.CallableAudit
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy


variable {slots : FunctionSlots} {args : List Value} {id : EnvId} {it holder : ObjectId}
  {outer : FunctionEnv} {name : JSString} {obj : Cell} {p : Property} {result : Outcome Value}

/-- States immediately after the delete expression, including the
allocation in the callee's realm if the delete was denied. -/
def DeletePost (home : Realm) (h : Heap) (holder : ObjectId) (obj : Cell) (name : JSString)
    (p : Property) (f : Heap) (out : Outcome Value) : Prop :=
  if p.configurable then
    f = h.set holder {obj with base := obj.base.remove (.str name)} ∧ out = .ok (.boolean true)
  else ∃ err, h.objects err = none ∧
    f = h.set err (errorCell (home.errorProto (.native .typeError))) ∧
      out = .error (.thrown (.object err))

theorem DeletePost.preserves (live : h.objects holder = some obj)
    (own : obj.base.own (.str name) = some p)
    (post : DeletePost home h holder obj name p f result) :
    Inherited.Change h f ∧ Callable.Published result := by
  unfold DeletePost at post
  split at post
  · rename_i cfg
    obtain ⟨rfl,rfl⟩ := post
    have change := Inherited.Change.delete live (.str name)
    simp only [Ordinary.delete,own,cfg,↓reduceIte] at change
    exact ⟨change,True.intro⟩
  obtain ⟨_,free,rfl,rfl⟩ := post
  exact ⟨.grow (.alloc free _),True.intro⟩

theorem delete_after_setup (shape : Concise slots) (fresh : h.envs id = none)
    (free : h.objects it = none) (outside : h.envs slots.scope = some (.function outer))
    (bound : outer.thisBinding = .initialized (.object holder)) (live : h.objects holder = some obj)
    (kind : Callable.Kind opts obj)
    (own : obj.base.own (.str name) = some p) :
    let entry := afterSetup h home fn slots args id it
    Runs D entry (exposeThrow home (finish (deletion home name))) f result ↔
      DeletePost home entry holder obj name p f result := by
  intro entry
  have self : Exact D entry resolveThisBinding entry (.object holder) :=
    lexical_this shape fresh outside bound
  have now : OrdinaryAt D entry holder obj := .of_kind (setup_fresh free _ _ live) kind
  unfold DeletePost
  cases cfg : p.configurable
  · exact fixed_body self (keep_here now own cfg)
  exact delete_body self (delete_here now own cfg) _ _

/-- The callback certificate for this actual changing body does not
assume that the property survives, or that it was configurable. -/
theorem Callback.deletes (shape : Concise slots) (found : h.objects fn = some c)
    (active : c.callable = true) (tag : c.flavor = .function slots) (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code (deletion home name)))
    (outside : h.envs slots.scope = some (.function outer))
    (bound : outer.thisBinding = .initialized (.object holder)) (live : h.objects holder = some obj)
    (kind : Callable.Kind opts obj)
    (own : obj.base.own (.str name) = some p) :
    Callback r D h fn recv args := by
  refine .of_body shape found active tag realm compiled ?_
  intro id it fresh free _ _ last out run
  exact DeletePost.preserves (setup_fresh free _ _ live) own
    ((delete_after_setup shape fresh free outside bound live kind own).mp run)

def DeleteResult (h : Heap) (home : Realm) (fn : ObjectId) (slots : FunctionSlots)
    (args : List Value) (holder : ObjectId) (obj : Cell) (name : JSString) (p : Property)
    (f : Heap) (result : Outcome Value) : Prop :=
  ∃ id it last, h.envs id = none ∧ h.objects it = none ∧ h.generators it = none ∧
    DeletePost home (afterSetup h home fn slots args id it) holder obj name p last result ∧
    f = {last with contexts := h.contexts}

theorem delete_iff (shape : Concise slots) (outside : h.envs slots.scope = some (.function outer))
    (bound : outer.thisBinding = .initialized (.object holder)) (live : h.objects holder = some obj)
    (kind : Callable.Kind opts obj)
    (own : obj.base.own (.str name) = some p) :
    ExecutesBody D h home fn slots args (deletion home name) f result ↔
      DeleteResult h home fn slots args holder obj name p f result := by
  constructor
  · rintro ⟨id,it,_,fresh,free,unused,run,rfl⟩
    exact ⟨id,it,_,fresh,free,unused,(delete_after_setup shape fresh free outside bound live kind own).mp run,rfl⟩
  rintro ⟨id,it,_,fresh,free,unused,post,rfl⟩
  exact ⟨id,it,_,fresh,free,unused,(delete_after_setup shape fresh free outside bound live kind own).mpr post,rfl⟩


theorem DeleteResult.published
    (post : DeleteResult h home fn slots args holder obj name p f result) :
    Callable.Published result := by
  obtain ⟨_,_,_,_,_,_,after,_⟩ := post
  unfold DeletePost at after
  split at after
  · obtain ⟨_,rfl⟩ := after;exact True.intro
  obtain ⟨_,_,_,rfl⟩ := after;exact True.intro

/-- The callee has already exposed a denied delete as a TypeError.
Exposing the result to the caller neither rewraps this object nor
allocates a second error in the caller's realm. -/
theorem application_delete (shape : Concise slots) (found : h.objects fn = some c)
    (active : c.callable = true) (tag : c.flavor = .function slots) (realm : c.realm = some home)
    (compiled : compileFunction home slots opts = .ok (code (deletion home name)))
    (outside : h.envs slots.scope = some (.function outer))
    (bound : outer.thisBinding = .initialized (.object holder)) (live : h.objects holder = some obj)
    (kind : Callable.Kind opts obj) (own : obj.base.own (.str name) = some p) :
    realized r D (application h f fn recv args result) ↔
      DeleteResult h home fn slots args holder obj name p f result := by
  have raw : ∀ f result, Runs D h (invoke fn (.call recv args)) f result ↔
      DeleteResult h home fn slots args holder obj name p f result :=
    fun _ _ => (invoked shape found tag realm compiled).trans (delete_iff shape outside bound live kind own)
  rw [application_iff ((callable_some _ _).mpr ⟨_,found,active⟩)]
  cases result with
  | ok => rw [BufferConstructors.exposed_ok,raw]
  | error abrupt =>
    rw [CollectionAbrupt.expose_error]
    constructor
    · rintro ⟨_,why,run,showing⟩
      have move := (raw _ _).mp run
      have ok := move.published
      cases why with
      | fault | returned => contradiction
      | thrown => obtain ⟨rfl,rfl⟩ := showing;exact move
    intro move
    have ok := move.published
    cases abrupt with
    | fault | returned => contradiction
    | thrown => exact ⟨_,_,(raw _ _).mpr move,rfl,rfl⟩

end Ecma262.Runtime.CallableAudit
