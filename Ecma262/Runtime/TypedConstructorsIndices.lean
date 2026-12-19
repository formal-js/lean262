module

public import Ecma262.Runtime.TypedConstructorsDispatch
public import Ecma262.IndexProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer StandardObjects
open BufferConstructors (filled localSlots)
open DataBlocks (zeros)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2200

structure Zeroed (h : Heap) (r : Realm) (e : Element) (o b : ObjectId) (n : Nat) : Prop where
  distinct : o ≠ b
  view : h.objects o = some (instanceCell (r.typedProto e) (fixedTypedArray b e 0 n))
  backing : h.objects b = some (filled r.arrayBufferProto (localSlots (e.size * n) none))
  bounded : e.size * n < 2^53

variable {h final : Heap} {r initial : Realm} {δ : Dispatch} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {access : SharedAccess}
    {e : Element} {o b : ObjectId} {i n : Nat} {x : Number} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Record.sized_shape (typed : Record r h e)
    (buffer : BufferConstructors.Record r h false access) (size : Sized r.options args n)
    (run : Runs dispatch h (construct (r.typedConstructor e) args) final (.ok o)) :
    h.objects o = none ∧ final.contexts = h.contexts ∧
      ∃ b, h.objects b = none ∧ Zeroed final r e o b n := by
  obtain ⟨fresh,b,unused,room,rfl⟩ := (typed.sized_iff buffer size).mp run
  have ne := diff unused
  rw [staged,Heap.get_other _ _ _ _ ne.symm] at unused
  exact ⟨fresh,rfl,b,unused,ne,finished_view ..,finished_buffer _ _ _ _ b n ne,room.1⟩

def zero (e : Element) : Numeric := if e.big then .bigint 0 else .number .zero

theorem decode_zero (e : Element) (little : Bool) :
    decodeElement e (zeros e.size) little = .done (zero e) := by
  have count : (zeros e.size).length = e.size := List.length_replicate
  have raw : unpack (endian little (zeros e.size)) = 0 := by
    cases little <;> cases e <;> try rfl
    all_goals rename_i f; cases f <;> rfl
  have num : Number.ofInt 0 = .zero := by decide +kernel
  have flt (f : Buffer.Format) : f.decode 0 = .zero := by cases f <;> decide +kernel
  simp only [decodeElement,count,dite_true,rawBytesToNumeric,raw]
  cases e <;> simp [zero,Element.big,Element.unsigned,num,flt] <;> rfl

theorem bytes_zero {n i : Nat} (inside : i < n) (e : Element) :
    ((zeros (e.size * n)).drop (i * e.size)).take e.size = zeros e.size := by
  have fits := Nat.mul_le_mul_right e.size inside
  rw [Nat.succ_mul,Nat.mul_comm n] at fits
  rw [zeros,List.drop_replicate,List.take_replicate,Nat.min_eq_left (by omega)]
  rfl

theorem Zeroed.valid (fresh : Zeroed h r e o b n) (idx : typedIndex x = some i) :
    Runs δ h (isValidIntegerIndex o x) h (.ok (decide (i < n))) := by
  refine .step (.read fresh.view) ?_
  simp only [Program.bind,instanceCell]
  refine .step (.read fresh.backing) ?_
  simp only [Program.bind,filled]
  refine .step .resolve ?_
  simp only [localSlots,BufferSlots.detached,Option.isNone_some,Bool.false_eq_true,
    ite_false,idx,Program.bind]
  refine .step (.read fresh.view) ?_
  simp only [Program.bind,instanceCell]
  refine .step (.read fresh.backing) ?_
  simp only [Program.bind,filled]
  refine .step .resolve (.step (.read fresh.backing) ?_)
  simp only [Program.bind,filled]
  refine .step .resolve ?_
  have bounds :
      (TypedWitness.mk o (fixedTypedArray b e 0 n) (some (e.size * n))).outOfBounds = false := by
    simp [TypedWitness.outOfBounds,fixedTypedArray,Nat.mul_comm n]
  change Runs δ h (.done (!(TypedWitness.mk o (fixedTypedArray b e 0 n)
    (some (e.size * n))).outOfBounds && decide (i < n))) _ _
  rw [bounds]
  exact .done

theorem Zeroed.value (fresh : Zeroed h r e o b n) (idx : typedIndex x = some i) :
    Runs δ h (typedArrayGetElement o x) h
      (.ok (if i < n then typedValue (zero e) else .undefined)) := by
  unfold typedArrayGetElement
  apply Runs.bind_normal (fresh.valid idx)
  by_cases inside : i < n
  · rw [ite_eq_left inside,decide_eq_true inside]
    refine .step (.read fresh.view) ?_
    simp only [Program.bind,instanceCell]
    refine .step (.read fresh.backing) ?_
    simp only [Program.bind,filled]
    refine .step .resolve (.step .resolve (.step .agent ?_))
    change Runs δ h ((decodeElement e
      (((zeros (e.size * n)).drop (x.intForBits.toNat * e.size)).take e.size)
      δ.host.agent.littleEndian).bind (fun a => .done (typedValue a))) _ _
    rw [((Index.typed_test x i).mp idx).2.2.2,bytes_zero inside,decode_zero]
    exact .done
  · rw [ite_eq_right inside,decide_eq_false inside]
    exact .done

theorem index {k : Key} {choice : NumericText.Choice}
    (name : Index.IntegerIndex choice k i) (realm : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (typedArrayKey realm k) h (.ok (some (Number.ofInt i))) ∧
    typedIndex (Number.ofInt i) = some i := by
  obtain ⟨⟨s,rfl,text⟩,bound⟩ := (Index.integer_iff _ _ _).mp name
  exact ⟨(Index.canonical_runs realm.options s δ h h _).mpr
    ⟨rfl,_,rfl,(Index.canonical_digits _ text bound _).mpr rfl⟩,
    (Index.typed_index_iff _ _).mpr (Index.at_ofInt _ bound)⟩

def currentRealm (h : Heap) (initial : Realm) :=
  (h.contexts.head?.map ExecutionContext.realm).getD initial

private theorem Zeroed.route (_fresh : Zeroed h r e o b n) (m : Method α) :
    (dispatch).body h.contexts o
      (instanceCell (r.typedProto e) (fixedTypedArray b e 0 n)) m =
    typedArrayBody (currentRealm h initial) o
      (instanceCell (r.typedProto e) (fixedTypedArray b e 0 n)) m := by
  rfl

def descriptor (e : Element) : Property := ⟨.data (typedValue (zero e)) true,true,true⟩

/-- The ordinary integer spelling is independent of every permitted
numeral choice. These are public internal-method calls on the object
returned by the constructor, not just pure element calculations. -/
theorem Zeroed.observations (fresh : Zeroed h r e o b n)
    {k : Key} {choice : NumericText.Choice} (name : Index.IntegerIndex choice k i)
    (recv : Value) :
    Runs dispatch h (invoke o (.get k recv)) h
        (.ok (if i < n then typedValue (zero e) else .undefined)) ∧
    Runs dispatch h (invoke o (.has k)) h (.ok (decide (i < n))) ∧
    Runs dispatch h (invoke o (.own k)) h
        (.ok (if i < n then some (descriptor e) else none)) ∧
    Runs dispatch h (invoke o (.delete k)) h (.ok (!decide (i < n))) := by
  obtain ⟨keyRun,idx⟩ := index name (currentRealm h initial) dispatch h
  have get := fresh.value (δ := dispatch) idx
  have valid := fresh.valid (δ := dispatch) idx
  constructor
  · exact (StringInstances.invoke_iff fresh.view (fresh.route (.get k recv))).mpr
      (Runs.bind_normal keyRun get)
  refine ⟨?_,?_,?_⟩
  · exact (StringInstances.invoke_iff fresh.view (fresh.route (.has k))).mpr
      (Runs.bind_normal keyRun valid)
  · apply (StringInstances.invoke_iff fresh.view (fresh.route (.own k))).mpr
    apply Runs.bind_normal keyRun
    apply Runs.bind_normal get
    split
    · unfold descriptor zero
      split <;> exact .done
    · exact .done
  · exact (StringInstances.invoke_iff fresh.view (fresh.route (.delete k))).mpr
      (Runs.bind_normal keyRun (Runs.bind_normal valid .done))

end Ecma262.Runtime.TypedConstructors
