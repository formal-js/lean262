module

public import Ecma262.Runtime.TypedIndex.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
open ArraySearch (Mode hit miss normalize ascending descending)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

open TypedConstructors (Zeroed Sized)
open BufferConstructors (filled localSlots)
open Buffer (Element)
variable {e : Element} {buf : ObjectId} {access : SharedAccess} {num : Numeric}

theorem zeroed_validate (fresh : Zeroed h r e o buf n) :
    validate δ (.object o) h final out ↔
      final = h ∧ out = .ok ⟨o,fixedTypedArray buf e 0 n,some (e.size * n)⟩ := by
  have known := fixed_validate (δ := δ) (final := final) (out := out)
    (view := fixedTypedArray buf e 0 n) (b := localSlots (e.size * n) none)
    fresh.view rfl fresh.backing rfl rfl
  have ok : (TypedWitness.mk o (fixedTypedArray buf e 0 n) (some (e.size * n))).outOfBounds = false := by
    simp [TypedWitness.outOfBounds,fixedTypedArray,Nat.mul_comm n]
  exact known.trans (by simp only [localSlots,BufferSlots.detached,Option.isNone_some,
    Bool.false_eq_true,ite_false,ok])

theorem enough (safe : len < 2^53) :
    numericLess (.bigint len) (.number (.ofInt len)) = some false := Index.bigint_not_less safe

private theorem target_check {len : Nat} (safe : len < 2^53) (size : w.length = len) :
    (if numericLess (.bigint w.length) (.number (.ofInt len)) = some true
        then failure .typeError else success target) = success target := by
  rw [size,enough safe]
  simp

private theorem validated (ins : TypedConstructors.Record r h e)
    (bufIns : BufferConstructors.Record r h false access) (safe : len < 2^53)
    (go : Runs dispatch h (construct (r.typedConstructor e) [.number (.ofInt len)]) mid (.ok target)) :
      followed (validate dispatch (.object target)) (fun w =>
        if numericLess (.bigint w.length) (.number (.ofInt len)) == some true
          then failure .typeError else success target) mid final out ↔
      final = mid ∧ out = .ok target := by
  obtain ⟨_,_,b,_,fresh⟩ := ins.sized_shape bufIns (Sized.number _ safe []) go
  simp [followed,zeroed_validate fresh]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,step⟩
    rw [target_check safe rfl] at step
    exact step
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,by rw [target_check safe rfl]; exact ⟨rfl,rfl⟩⟩

theorem sameType_iff (found : h.objects o = some c) (typed : c.typedArray = some view)
    (ins : TypedConstructors.Record r h view.element)
    (bufIns : BufferConstructors.Record r h false access) (safe : len < 2^53) :
    sameType dispatch r o len h final out ↔
      Runs dispatch h (construct (r.typedConstructor view.element) [.number (.ofInt len)]) final out := by
  constructor
  · rintro (⟨_,_,slotsOK,run⟩|⟨_,bad,_⟩)
    · obtain ⟨rfl,eq⟩ := (slots_at found typed).mp slotsOK
      cases eq
      rcases run with ⟨_,_,go,step⟩|⟨_,go,rfl⟩
      · obtain ⟨rfl,rfl⟩ := (validated ins bufIns safe go).mp step
        exact go
      · exact go
    · cases ((slots_at found typed).mp bad).2
  · intro go
    refine .inl ⟨h,view,(slots_at found typed).mpr ⟨rfl,rfl⟩,?_⟩
    cases out with
    | error e => exact .inr ⟨_,go,rfl⟩
    | ok target => exact .inl ⟨_,_,go,(validated ins bufIns safe go).mpr ⟨rfl,rfl⟩⟩

theorem sameType_shape (found : h.objects o = some c) (typed : c.typedArray = some view)
    (ins : TypedConstructors.Record r h view.element)
    (bufIns : BufferConstructors.Record r h false access) (safe : len < 2^53)
    (created : sameType dispatch r o len h final (.ok target)) :
    h.objects target = none ∧ final.contexts = h.contexts ∧
    ∃ buf, h.objects buf = none ∧ Zeroed final r view.element target buf len :=
  ins.sized_shape bufIns (Sized.number _ safe []) ((sameType_iff found typed ins bufIns safe).mp created)

theorem write_replacement (fresh : Zeroed h r e target buf len) (inside : i < len)
    (compatible : e.compatible num) :
    let agent := δ.host.agent
    let raw := Buffer.numericToRawBytes agent.nan 0 e num agent.littleEndian compatible
    let ys := replaceBytes (DataBlocks.zeros (e.size * len)) (i * e.size) raw
    write δ r o target (.finite i) num i h
      (h.set buf (TypedConstructors.localBuffer r e len ys)) (.ok ()) := by
  have pos : 0 < e.size := by cases e with | float f => cases f <;> decide | _ => decide
  have safe : i < 2^53 :=
    Nat.lt_trans inside (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pos) fresh.bounded)
  rw [replacement,← run_set]
  exact fresh.localBuffer.write ((Index.typed_index_iff _ _).mpr (Index.at_ofInt i safe))
    inside compatible _

end Ecma262.Runtime.TypedIndex
