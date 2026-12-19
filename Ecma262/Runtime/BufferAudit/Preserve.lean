module

public import Ecma262.Runtime.BufferAudit
public import Ecma262.Runtime.TypedConstructorsDispatch

@[expose] public section

namespace Ecma262.Runtime.BufferAudit
open StandardObjects ReferenceRecords BufferConstructors WeakConstructors
set_option maxRecDepth 1024
set_option maxHeartbeats 240000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h z : Heap} {δ : Dispatch} {args : List Value}
    {o fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {recv v : Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {shared : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

open TemplateAudit (Exact)
open TypedConstructors (Sized finished finished_view finished_buffer)

theorem preserved (ins : Record r h shared access)
    (global : globalValue r shared access ≠ none)
    (same : ∀ x, h.objects x ≠ none → z.objects x = h.objects x) :
    Record r z shared access := by
  have prop {x k item} (found : own h x k = some item) : own z x k = some item := by
    unfold own at *
    rw [same x (by intro no; rw [no] at found; contradiction)]
    exact found
  have mem {x k raw n code} (link : Member r h x k raw n code) : Member r z x k raw n code := by
    obtain ⟨g,label,desc,named,entry⟩ := link
    obtain ⟨_,found,_⟩ := entry.live
    exact ⟨g,label,prop desc,named,entry.after (same _ (by simp [found]))⟩
  obtain ⟨_,found,_⟩ := ins.constructor.live
  refine ⟨ins.constructor.after (same _ (by simp [found])),?_,prop ins.forward,prop ins.backward,
    prop ins.tag,?_,mem ins.species,fun no => mem (ins.isView no),fun row ok => mem (ins.methods row ok)⟩
  · rw [← ins.global] at global ⊢
    unfold own at *
    rw [same _ (by intro no; rw [no] at global; exact global rfl)]
  · obtain ⟨x,live,rest⟩ := ins.ordinary
    exact ⟨x,(same _ (by simp [live])).trans live,rest⟩

theorem added (ins : Record r h false access) (fresh : h.objects o = none) (x : Cell) :
    Record r (h.set o x) false access := by
  apply preserved (h := h) ins (by simp [globalValue])
  exact fun i used => Heap.get_other h o i x (by rintro rfl; exact used fresh)

theorem backed (ins : Record r h false access) (found : h.objects o = some c)
    (view : c.hasViewedBuffer = flag) :
    Exact dispatch h (staticCall r .undefined [.object o]) h (.boolean flag) := by
  rw [← view]
  exact isView ins found .undefined []

theorem fixed_count {count : Nat} (ins : Record r h false access)
    (found : h.objects o = some (filled r.arrayBufferProto (localSlots count none))) :
    Exact dispatch h (Field.fetch r (.object o) (.bytes false)) h (.number (.ofInt count)) := by
  have reported := (Field.public_local (initial := initial) (opts := opts) (host := host)
    (policy := policy) (b := localSlots count none) ins found rfl rfl).1
  have data : (localSlots count none).detached = false := rfl
  have size : (localSlots count none).byteLength = count := rfl
  simp only [data,size,Bool.false_eq_true,ite_false] at reported
  exact reported

theorem new_view {e : Buffer.Element} {buf : ObjectId} {n : Nat}
    (ins : Record r h false access) (typed : TypedConstructors.Record r h e)
    (size : Sized r.options args n) (fresh : h.objects o = none) (space : h.objects buf = none)
    (ne : o ≠ buf) (fits : e.size * n < 2^53) (yes : ∀ x count, host.canAllocate x count false = true) :
    let last := finished h r e o buf n
    Runs dispatch h (construct (r.typedConstructor e) args) last (.ok o) ∧
    Exact dispatch last (staticCall r .undefined [.object o]) last (.boolean true) ∧
    Exact dispatch last (staticCall r .undefined [.object buf]) last (.boolean false) ∧
    Exact dispatch last (Field.fetch r (.object buf) (.bytes false)) last
      (.number (.ofInt ((e.size * n) : Nat))) := by
  intro last
  have live : Record r last false access := by
    apply preserved (h := h) ins (by simp [globalValue])
    intro x used
    have a : x ≠ o := by rintro rfl; exact used fresh
    have b : x ≠ buf := by rintro rfl; exact used space
    rw [show last = finished h r e o buf n from rfl,finished,Heap.get_other _ _ _ _ a,
      unchanged b,TypedConstructors.staged,Heap.get_other _ _ _ _ a]
  have found := finished_buffer h r e o buf n ne
  refine ⟨(typed.sized_iff ins size).mpr ?_,?_,?_,?_⟩
  · refine ⟨fresh,buf,?_,⟨fits,yes _ _,by intros; contradiction⟩,rfl⟩
    rw [TypedConstructors.staged,Heap.get_other _ _ _ _ ne.symm]
    exact space
  · exact backed live (finished_view h r e o buf n) rfl
  · exact backed live found rfl
  · exact fixed_count live found

end Ecma262.Runtime.BufferAudit
