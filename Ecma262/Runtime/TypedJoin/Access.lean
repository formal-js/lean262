module

public import Ecma262.Runtime.TypedPublic
public import Ecma262.Runtime.ArrayJoin

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

open CollectionAbrupt (expose_error)

/-- An ordinary Get on %TypedArray%.prototype with the specified
receiver. This handles the inherited getter and direct Reflect.get. -/
def access (r : Realm) (k : Key) (recv : Value) :=
  invoke r.typedArrayProto (.get k recv)

def Getter (r : Realm) (h : Heap) (k : Key) (name : JSString) (op : TypedMethod) (fn : ObjectId) :=
  own h r.typedArrayProto k = some ⟨.accessor (some fn) none,false,true⟩ ∧
  Entry r h fn (.typedMethod op) name 0 false

theorem fetch (ins : Abstract r h) (link : Getter r h k name op fn) :
    Runs dispatch h (access r k recv) z out ↔
      Runs dispatch h (call (.object fn) recv []) z out := by
  obtain ⟨c,found,flavor,plain,_⟩ := ins.ordinary
  have desc := link.1
  simp only [own,found,Option.bind_some] at desc
  have read : TemplateAudit.Exact dispatch h (invoke r.typedArrayProto (.own k))
      h (some ⟨.accessor (some fn) none,false,true⟩) := by
    intro last result
    rw [StringInstances.invoke_iff found (p := .done (some ⟨.accessor (some fn) none,false,true⟩))
      (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,desc])]
    exact ArrayInstances.done_iff
  rw [access,StringInstances.invoke_iff found (p := ordinaryGet r.typedArrayProto k recv)
    (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody])]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind read]

theorem observed (ins : Abstract r h) (link : Getter r h k name op fn)
    (body : run dispatch (typedMethod r op recv []) = sem) :
    Runs dispatch h (access r k recv) z out ↔
      ArrayPublic.observe r fn sem h z out := by
  rw [fetch ins link,link.2.call_iff,wrap,GlobalAudit.restored]
  change run dispatch (builtinCall r fn (.typedMethod op) recv [] opts) = sem at body
  rw [← body]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem getter (ins : Abstract r h) (listed : (label,op) ∈ typedGetters)
    (body : run dispatch (typedMethod r op recv []) = sem) :
    ∃ fn name, name.val = getterName label ∧ Getter r h (.str label) name op fn ∧
      ∀ z out, Runs dispatch h (access r (.str label) recv) z out ↔
        ArrayPublic.observe r fn sem h z out := by
  obtain ⟨name,named,fn,desc,entry⟩ := ins.getters _ listed
  have link : Getter r h (.str label) name op fn := ⟨desc,entry⟩
  exact ⟨fn,name,named,link,fun _ _ => observed ins link body⟩

/-- Both public toString properties denote the very same function.
The function uses the live join property and imposes no typed brand. -/
theorem public_display (ins : Abstract r h) (arr : Flatten.Installed r h)
    (recv : Value) (args : List Value) :
    ∃ fn, Flatten.Link r h (lit "toString") 0 .arrayToString fn ∧
      TypedPublic.Link r h (lit "toString") 0 .arrayToString fn ∧
      ∀ z out, (Runs dispatch h (TypedPublic.publicCall r (lit "toString") recv args) z out ↔
        Runs dispatch h (Flatten.publicCall r (lit "toString") recv args) z out) ∧
        (Runs dispatch h (TypedPublic.publicCall r (lit "toString") recv args) z out ↔
        ArrayPublic.observe r fn (ArrayJoin.display dispatch r recv) h z out) := by
  obtain ⟨fn,orig,spec⟩ := ArrayJoin.public_display (base := base) (opts := opts)
    (host := host) (policy := policy) arr recv args
  have same : TypedPublic.Link r h (lit "toString") 0 .arrayToString fn :=
    ⟨ins.string.trans orig.1,orig.2⟩
  refine ⟨fn,orig,same,fun z out => ?_⟩
  have actual := TypedPublic.observed (initial := base) (opts := opts) (host := host)
    (policy := policy) (recv := recv) (args := args) (final := z) (out := out)
    ins same ArrayJoin.run_display
  exact ⟨actual.trans (spec z out).symm,actual⟩

end Ecma262.Runtime.TypedJoin
