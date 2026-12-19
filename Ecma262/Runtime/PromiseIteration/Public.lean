module

public import Ecma262.Runtime.PromiseIteration.Boundary

@[expose] public section

namespace Ecma262.Runtime.PromiseIteration
open ReferenceRecords
open PromiseAudit (Entry Record Installed Code entered)
open StandardObjects (own Attributes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h f : Heap} {fn : ObjectId}
    {kind : Combinator} {recv v : Value} {args : List Value} {i : Nat}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch caller opts host policy

def label : Combinator → JSString
  | .all => lit "all"
  | .allSettled => lit "allSettled"
  | .any => lit "any"
  | .race => lit "race"

def offset : Combinator → Nat
  | .all => 0
  | .allSettled => 1
  | .any => 2
  | .race => 3

theorem member (kind : Combinator) :
    (label kind,1,PromiseAudit.Tag.combine kind) ∈ PromiseAudit.statics := by
  cases kind <;> decide

def publicCall (r : Realm) (kind : Combinator) (recv : Value) (args : List Value) :
    Program Value := do
  call (← get r.promiseConstructor (.str (label kind))) recv args

/-- A single certificate for both the final-realm verification and
the earlier proof that tracks the sequence of fresh function IDs. -/
structure Link (r : Realm) (h : Heap) (kind : Combinator) (fn : ObjectId) : Prop where
  ctor : PromiseAudit.Constructor r h r.promiseConstructor
  field : own h r.promiseConstructor (.str (label kind)) = some (Attributes.data {} (.object fn))
  entry : Entry r h fn (.promiseCombine kind) (label kind) 1 false

theorem linked (ins : Record r h) (kind : Combinator) : ∃ fn, Link r h kind fn := by
  obtain ⟨fn,field,entry⟩ := ins.staticsAt _ (member kind)
  exact ⟨fn,ins.constructorAt,field,entry⟩

theorem by_index (ins : Installed r h i) (kind : Combinator) :
    Link r h kind ⟨i+offset kind⟩ := by
  have listed : (i+offset kind,label kind,1,Builtin.promiseCombine kind) ∈ PromiseAudit.functions i := by
    cases kind <;> simp [offset,label,PromiseAudit.functions]
  refine ⟨ins.properties.constructorAt,?_,?_⟩
  · simp only [own,ins.ctor,Option.bind_some]
    cases kind <;> rfl
  · exact ⟨_,ins.methods _ _ _ _ listed,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem lookup (link : Link r h kind fn) :
    TemplateAudit.Exact dispatch h (get r.promiseConstructor (.str (label kind))) h (.object fn) := by
  obtain ⟨_,live,tag,_⟩ := link.ctor.live
  have field := link.field
  simp only [own,live,Option.bind_some,Attributes.data] at field
  apply ProxyAudit.exact_data live _ field
  simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]

theorem call_iff (code : Code r h fn (.promiseCombine kind)) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      ArrayPublic.observe r fn (combined dispatch r kind recv (argument args 0)) h f out := by
  rw [code.call_iff,PromiseAudit.active,GlobalAudit.restored]
  change (∃ m, Runs dispatch (entered r fn h)
      (exposeThrow r (promiseCombine r kind recv (argument args 0))) m out ∧
      f = {m with contexts := h.contexts}) ↔ _
  rw [← run_combined (TemplateAudit.ecma _ _ _ _)]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,run]; rfl
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem public_iff (link : Link r h kind fn) :
    Runs dispatch h (publicCall r kind recv args) f out ↔
      ArrayPublic.observe r fn (combined dispatch r kind recv (argument args 0)) h f out := by
  change Runs _ _ (Program.bind (get r.promiseConstructor (.str (label kind)))
    (fun function => call function recv args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind (lookup link),call_iff link.entry.code]

theorem installed (ins : Record r h) (kind : Combinator) (recv : Value) (args : List Value) :
    ∃ fn, Link r h kind fn ∧ ∀ f out,
      Runs dispatch h (publicCall r kind recv args) f out ↔
        ArrayPublic.observe r fn (combined dispatch r kind recv (argument args 0)) h f out := by
  obtain ⟨_,link⟩ := linked ins kind
  exact ⟨_,link,fun _ _ => public_iff link⟩

theorem public_promise (ins : Record r h)
    (act : Runs dispatch h (publicCall r kind recv args) f (.ok v)) :
    ∃ fn ctor m cap last, Link r h kind fn ∧ recv = .object ctor ∧
      Runs dispatch (entered r fn h) (newPromiseCapability r recv) m (.ok cap) ∧
      begin dispatch r kind ctor (argument args 0) cap m last (.ok v) ∧
      v = .object cap.promise ∧ f = {last with contexts := h.contexts} := by
  obtain ⟨_,link⟩ := linked ins kind
  obtain ⟨_,body,eq⟩ := (public_iff link).mp act
  obtain ⟨_,_,_,obj,made,work,ok⟩ := returned body
  rw [← PromiseAudit.run_capability] at made
  exact ⟨_,_,_,_,_,link,obj,made,work,ok,eq⟩

end Ecma262.Runtime.PromiseIteration
