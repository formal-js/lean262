module

public import Ecma262.Runtime.ArrayIteration.Step

@[expose] public section

namespace Ecma262.Runtime.ArrayIteration
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

open TemplateAudit (Exact)
open ProxyAudit (exact_bind exact_data)
open StandardObjects (own Attributes)
open CollectionAbrupt (Published expose_error)
open Enumeration (publish hasDone)

theorem Installed.after (ins : Installed r h)
    (keep : ∀ obj, h.objects obj ≠ none → final.objects obj = h.objects obj) :
    Installed r final := by
  obtain ⟨cell,found,rest⟩ := ins.prototype
  have saved := keep _ (by simp [found] : h.objects r.arrayIteratorProto ≠ none)
  obtain ⟨f,desc,entry⟩ := ins.next
  obtain ⟨_,present,_⟩ := entry.live
  exact ⟨⟨_,saved.trans found,rest⟩,by rw [own,saved]; exact ins.tag,
    f,by rw [own,saved]; exact desc,entry.after (keep _ (by simp [present]))⟩

theorem Installed.fresh (ins : Installed r h) (space : h.objects g = none) (c : Cell) :
    Installed r (h.set g c) :=
  ins.after (fun i live => Heap.get_other h g i c (by rintro rfl; exact live space))

theorem Installed.read (ins : Installed r h) (link : Next r h fn) (recv : Value) :
    Exact dispatch h (invoke r.arrayIteratorProto (.get (key "next") recv)) h (.object fn) := by
  obtain ⟨cell,found,flavor,plain,_⟩ := ins.prototype
  have desc := link.1
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  apply exact_data found _ desc
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]

/-- Retrieve the prototype method, including for a borrowed call. -/
def borrowed (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  let f ← get r.arrayIteratorProto (key "next")
  call f recv args

theorem next_call (link : Next r h fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
      ArrayPublic.observe r fn (next dispatch r recv) h final out := by
  rw [link.2.call_iff,wrap,GlobalAudit.restored]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,← run_next,run]
    rfl
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,← run_next,run]
    constructor
    · rintro ⟨_,⟨_,_,a,b⟩,c⟩
      exact ⟨_,_,_,a,b,c⟩
    · rintro ⟨_,_,_,a,b,c⟩
      exact ⟨_,⟨_,_,a,b⟩,c⟩

theorem public_iff (ins : Installed r h) (link : Next r h fn) :
    Runs dispatch h (borrowed r recv args) final out ↔
      ArrayPublic.observe r fn (next dispatch r recv) h final out := by
  change Runs _ _ (Program.bind (invoke r.arrayIteratorProto
    (.get (key "next") (.object r.arrayIteratorProto))) _) _ _ ↔ _
  rw [exact_bind (ins.read link _)]
  exact next_call link

/-- A direct next invocation walks the prototype chain. If the instance
has its own next property, the borrowed call theorem still applies. -/
theorem inherited (ins : Installed r h) (link : Next r h fn) (seen : h.objects g = some c)
    (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (parent : c.base.prototype = some r.arrayIteratorProto)
    (absent : c.base.own (key "next") = none) :
    Runs dispatch h (invokeValue r (.object g) (key "next") args) final out ↔
      ArrayPublic.observe r fn (next dispatch r (.object g)) h final out := by
  have missing : Exact dispatch h (invoke g (.own (key "next"))) h none := by
    intro last answer
    rw [StringInstances.invoke_iff seen (p := .done none) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody,absent])]
    exact ArrayInstances.done_iff
  have proto : Exact dispatch h (invoke g .getProto) h (some r.arrayIteratorProto) := by
    intro last answer
    rw [StringInstances.invoke_iff seen (p := .done (some r.arrayIteratorProto)) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody,parent])]
    exact ArrayInstances.done_iff
  have data : Exact dispatch h (get g (key "next")) h (.object fn) := by
    intro last answer
    unfold get
    rw [StringInstances.invoke_iff seen (p := ordinaryGet g (key "next") (.object g))
      (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody])]
    simp only [ordinaryGet,Bind.bind,exact_bind missing,exact_bind proto]
    exact ins.read link _ last answer
  change Runs _ _ (Program.bind (get g (key "next")) (fun f => call f (.object g) args)) _ _ ↔ _
  rw [exact_bind data,next_call link]

theorem read_slot (seen : h.objects g = some c) {k : Cell → Effect α} :
    followed (objectSlot g) k h final out ↔ k c h final out := ReferenceRecords.object_at seen

theorem next_slot (seen : h.objects g = some c) (slot : c.arrayIterator = some it) :
    next δ r (.object g) h final out ↔ active δ r g it h final out := by
  rw [next,read_slot seen,slot]

theorem first (ins : Installed r h) (seen : h.objects g = some (iterCell r o kind))
    (link : Next r h fn) :
    Runs dispatch h (invokeValue r (.object g) (key "next") args) final (.ok v) ↔
      ∃ stop, active dispatch r g ⟨some o,0,kind⟩ (enter h r fn) stop (.ok v) ∧
        final = {stop with contexts := h.contexts} := by
  rw [inherited ins link seen rfl rfl rfl rfl,ArrayPublic.observe]
  simp only [next_slot (h := enter h r fn) (c := iterCell r o kind) (g := g)
    (it := ⟨some o,0,kind⟩) seen rfl]

def incompatible (h : Heap) : Value → Prop
  | .object g => ∃ c, h.objects g = some c ∧ c.arrayIterator = none
  | _ => True

theorem wrong (ins : Installed r h) (bad : incompatible h recv) (fresh : h.objects err = none) :
    Runs dispatch h (borrowed r recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨f,link⟩ := ins.next
  refine (public_iff ins link).mpr
    ⟨enter h r f,_,.fault .typeError,?_,⟨_,fresh,rfl,rfl⟩,rfl⟩
  cases recv <;> try exact ⟨rfl,rfl⟩
  obtain ⟨c,seen,no⟩ := bad
  exact .inl ⟨_,c,⟨_,seen,rfl,rfl⟩,by simp only [no]; exact ⟨rfl,rfl⟩⟩

theorem completed (ins : Installed r h) (seen : h.objects g = some c)
    (slot : c.arrayIterator = some it) (done : it.target = none) :
    Runs dispatch h (borrowed r (.object g) args) final out ↔
    presentation r .undefined true h final out := by
  obtain ⟨f,link⟩ := ins.next
  rw [public_iff ins link]
  have read (z : Heap) (answer : Outcome Value) :
      next dispatch r (.object g) (enter h r f) z answer ↔
        presentation r .undefined true (enter h r f) z answer := by
    rw [next_slot (h := enter h r f) (g := g) (c := c) seen slot,active,done]
  cases out with
  | ok result =>
    simp only [ArrayPublic.observe,read,presentation]
    constructor
    · rintro ⟨_,⟨_,fresh,rfl,eq⟩,rfl⟩
      exact ⟨_,fresh,rfl,eq⟩
    · rintro ⟨_,fresh,rfl,eq⟩
      exact ⟨_,⟨_,fresh,rfl,eq⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,read,presentation]

end Ecma262.Runtime.ArrayIteration
