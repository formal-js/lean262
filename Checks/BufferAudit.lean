import Checks.Constructors
import Ecma262.Runtime.BufferAudit.Preserve

namespace Checks.BufferAudit
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.BufferAudit Runtime.BufferConstructors
open Runtime.TemplateAudit (Exact)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2200

/-- From realm startup, construct any concrete typed array using its
length overload. The same installed static function returns true for
the new view and false for the new backing store. -/
theorem constructed (p : Policies) (e : Buffer.Element) (n : Nat)
    (small : n < 2^53) (fits : e.size * n < 2^53) :
    let r := realm p
    let δ := stageDispatch r
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      let o : ObjectId := ⟨b.next⟩
      let buf : ObjectId := ⟨b.next+1⟩
      let last := TypedConstructors.finished b.heap r e o buf n
      Runs δ b.heap (construct (r.typedConstructor e) [.number (.ofInt n)]) last (.ok o) ∧
      Exact δ last (staticCall r .undefined [.object o]) last (.boolean true) ∧
      Exact δ last (staticCall r .undefined [.object buf]) last (.boolean false) ∧
      Exact δ last (Field.fetch r (.object buf) (.bytes false)) last
        (.number (.ofInt ((e.size * n) : Nat))) := by
  intro r δ
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have buffers : Runtime.BufferConstructors.Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  have typed : Runtime.TypedConstructors.Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  refine ⟨a,b,boot,?_⟩
  exact new_view (initial := r) (opts := {}) (host := {agentSignifier := r.agentSignifier})
    (policy := some StableSort.policy) (buffers false) (typed e)
    (TypedConstructors.Sized.number _ small []) (boot.free ⟨b.next⟩ (Nat.le_refl _))
    (boot.free ⟨b.next+1⟩ (Nat.le_succ _)) (by simp) fits (fun _ _ => rfl)

variable {h : Heap} {r : Realm} {o : ObjectId} {access : SharedAccess}

def check (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) (v : Bool) :=
  Exact (ecmaDispatch r) (h.set o c) (staticCall r .undefined [.object o])
    (h.set o c) (.boolean v)

theorem slot_only (ins : Record r h false access) (fresh : h.objects o = none)
    (p : ObjectId) (e : Buffer.Element) (absent : Bool) (view : DataViewSlots)
    (target handler : ObjectId) :
    check r h o (typedArrayCreate p) true ∧
    check r h o (pendingView p e absent) true ∧
    check r h o (ordinaryWithSlots (some p)
      ["DataView","ViewedArrayBuffer","ByteLength","ByteOffset"]) true ∧
    check r h o {base := Ordinary.create (some p),dataView := some view} true ∧
    check r h o {base := Ordinary.create none,flavor := .proxy (some (target,handler))} false ∧
    check r h o {base := Ordinary.create none,flavor := .proxy none} false := by
  have go (c : Cell) : check r h o c c.hasViewedBuffer :=
    isView (added ins fresh c) (Heap.get_set ..) .undefined []
  exact ⟨go _,go _,go _,go _,go _,go _⟩

end Checks.BufferAudit
