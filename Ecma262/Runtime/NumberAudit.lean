module

public import Ecma262.Runtime.NumberAudit.Arguments

@[expose] public section

namespace Ecma262.Runtime.NumberAudit
open NumberFormat ReferenceRecords
open WeakConstructors (Entry enter wrap)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {x y : Number} {m : Magnitude}
local notation "dispatch" => ecmaDispatch initial opts host policy

open StandardObjects (own Attributes)
open ProxyAudit (exact_bind)
open TemplateAudit (Exact)
variable {o : ObjectId} {c : Cell}

theorem Installed.after (installed : Installed r h)
    (unchanged : ∀ o, h.objects o ≠ none → final.objects o = h.objects o) : Installed r final := by
  have prop {i k value} (found : own h i k = some value) : own final i k = some value := by
    unfold own at *
    rw [unchanged i (by intro no; rw [no] at found; contradiction)]
    exact found
  refine ⟨prop installed.back,?_,?_⟩
  · obtain ⟨c,seen,rest⟩ := installed.ordinary
    exact ⟨c,(unchanged _ (by simp [seen])).trans seen,rest⟩
  · intro op
    obtain ⟨fn,desc,entry⟩ := installed.methods op
    obtain ⟨_,atFn,_⟩ := entry.live
    exact ⟨fn,prop desc,entry.after (unchanged fn (by simp [atFn]))⟩

theorem Installed.fresh (installed : Installed r h) (space : h.objects o = none)
    (obj : Cell) : Installed r (h.set o obj) :=
  installed.after (fun i live => Heap.get_other h o i obj (by rintro rfl; exact live space))

theorem Installed.read (installed : Installed r h) (link : Link r h op fn) (recv : Value) :
    Exact dispatch h (invoke r.numberProto (.get (.str (label op)) recv)) h (.object fn) := by
  obtain ⟨c,found,flavor,plain,_⟩ := installed.ordinary
  have desc := link.1
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  apply ProxyAudit.exact_data found _ desc
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]

/-- Ordinary boxes inherit the function. A shadowing own property is not
ignored. The receiver forwarded to the method remains the original one. -/
theorem Installed.inherited (installed : Installed r h)
    (found : h.objects o = some c) (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (parent : c.base.prototype = some r.numberProto)
    (absent : c.base.own (.str (label op)) = none) :
    Runs dispatch h (Program.bind (invoke o (.get (.str (label op)) recv))
      (fun v => call v recv args)) final out ↔
    Runs dispatch h (publicCall r op recv args) final out := by
  obtain ⟨fn,link⟩ := installed.methods op
  have missing : Exact dispatch h (invoke o (.own (.str (label op)))) h none := by
    intro last answer
    rw [StringInstances.invoke_iff found (p := .done none) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody,absent])]
    exact ArrayInstances.done_iff
  have proto : Exact dispatch h (invoke o .getProto) h (some r.numberProto) := by
    intro last answer
    rw [StringInstances.invoke_iff found (p := .done (some r.numberProto)) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody,parent])]
    exact ArrayInstances.done_iff
  have data : Exact dispatch h (invoke o (.get (.str (label op)) recv)) h (.object fn) := by
    intro last answer
    rw [StringInstances.invoke_iff found (p := ordinaryGet o (.str (label op)) recv)
      (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody])]
    simp only [ordinaryGet,Bind.bind,exact_bind missing,exact_bind proto]
    exact installed.read link recv last answer
  rw [exact_bind data,installed.public_iff link,link.2.call_iff]

theorem Installed.boxed (installed : Installed r h)
    (found : h.objects o = some c) (plain : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (parent : c.base.prototype = some r.numberProto)
    (absent : c.base.own (.str (label op)) = none) :
    Runs dispatch h (invokeValue r (.object o) (.str (label op)) args) final out ↔
    Runs dispatch h (publicCall r op (.object o) args) final out :=
  installed.inherited found plain untyped parent absent

def box (r : Realm) (x : Number) : Cell :=
  { base := Ordinary.create (some r.numberProto), primitive := some (.number x) }

/-- Invoke on a Number primitive performs GetV via a temporary Number box.
All call effects take place after the allocation, with primitive this. -/
theorem Installed.primitive (installed : Installed r h) :
    Runs dispatch h (invokeValue r (.number x) (.str (label op)) args) final out ↔
    ∃ o, h.objects o = none ∧
      Runs dispatch (h.set o (box r x)) (publicCall r op (.number x) args) final out := by
  change Runs _ _ (Program.bind (Program.bind (alloc (box r x))
    (fun o => invoke o (.get (.str (label op)) (.number x))))
    (fun v => call v (.number x) args)) _ _ ↔ _
  rw [Program.bind_assoc,Conventions.steps_iff]
  have allocation {mid : Heap} {answer : Outcome ObjectId} :
      Runs dispatch h (alloc (box r x)) mid answer ↔ allocate (box r x) h mid answer := by
    change run dispatch _ _ _ _ ↔ _
    rw [run_alloc]
  simp only [allocation,allocate]
  constructor
  · rintro ⟨_,_,⟨o,fresh,rfl,rfl⟩,go⟩
    exact ⟨o,fresh,((installed.fresh fresh _).inherited (Heap.get_set ..)
      rfl rfl rfl (op := op) rfl).mp go⟩
  · rintro ⟨o,fresh,go⟩
    exact ⟨_,_,⟨o,fresh,rfl,rfl⟩,((installed.fresh fresh _).inherited (Heap.get_set ..)
      rfl rfl rfl (op := op) rfl).mpr go⟩

theorem Installed.primitive_bound (installed : Installed r h)
    (go : Runs dispatch h (invokeValue r (.number x) (.str (label op)) args) final (.ok v)) :
    size v ≤ limit op := by
  obtain ⟨o,space,call⟩ := installed.primitive.mp go
  exact (installed.fresh space _).bound call

end Ecma262.Runtime.NumberAudit
