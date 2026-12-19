module

public import Ecma262.Runtime.TypedConstructorsIndices
public import Ecma262.Runtime.TypedConstructorsConversion

@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer StandardObjects
open BufferConstructors (filled)
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def localBuffer (r : Realm) (e : Element) (n : Nat) (xs : Bytes) : Cell :=
  filled r.arrayBufferProto {data := some (.localBytes xs),byteLength := e.size * n}

structure Local (h : Heap) (r : Realm) (e : Element) (o b : ObjectId)
    (n : Nat) (xs : Bytes) : Prop where
  distinct : o ≠ b
  view : h.objects o = some (instanceCell (r.typedProto e) (fixedTypedArray b e 0 n))
  backing : h.objects b = some (localBuffer r e n xs)
  count : xs.length = e.size * n

variable {h : Heap} {r initial : Realm} {δ : Dispatch} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {e : Element} {o b : ObjectId}
    {i n : Nat} {x : Number} {xs : Bytes} {num : Numeric}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Zeroed.localBuffer (fresh : Zeroed h r e o b n) :
    Local h r e o b n (DataBlocks.zeros (e.size * n)) :=
  ⟨fresh.distinct,fresh.view,fresh.backing,List.length_replicate⟩

theorem Local.fits (data : Local h r e o b n xs) (inside : i < n) :
    i * e.size + e.size ≤ xs.length := by
  rw [data.count,Nat.mul_comm e.size,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ inside

theorem Local.valid (data : Local h r e o b n xs)
    (idx : typedIndex x = some i) (inside : i < n) :
    Runs δ h (isValidIntegerIndex o x) h (.ok true) := by
  refine .step (.read data.view) ?_
  simp only [Program.bind,instanceCell]
  refine .step (.read data.backing) ?_
  simp only [Program.bind,localBuffer,filled]
  refine .step .resolve ?_
  simp only [BufferSlots.detached,Option.isNone_some,Bool.false_eq_true,
    ite_false,idx,Program.bind]
  refine .step (.read data.view) ?_
  simp only [Program.bind,instanceCell]
  refine .step (.read data.backing) ?_
  simp only [Program.bind,localBuffer,filled]
  refine .step .resolve (.step (.read data.backing) ?_)
  simp only [Program.bind,localBuffer,filled]
  refine .step .resolve ?_
  have bounds :
      (TypedWitness.mk o (fixedTypedArray b e 0 n) (some (e.size * n))).outOfBounds = false := by
    simp [TypedWitness.outOfBounds,fixedTypedArray,Nat.mul_comm n]
  change Runs δ h (.done (!(TypedWitness.mk o (fixedTypedArray b e 0 n)
    (some (e.size * n))).outOfBounds && decide (i < n))) _ _
  rw [bounds,decide_eq_true inside]
  exact .done

theorem Local.write (data : Local h r e o b n xs) (idx : typedIndex x = some i)
    (inside : i < n) (matchType : e.compatible num) (realm : Realm) :
    let agent := δ.host.agent
    let raw := numericToRawBytes agent.nan 0 e num agent.littleEndian matchType
    let ys := replaceBytes xs (i * e.size) raw
    Runs δ h (typedArraySetElement realm o x (typedValue num))
      (h.set b (localBuffer r e n ys)) (.ok ()) := by
  intro agent raw ys
  have slots : Runs δ h (typedArraySlots o) h (.ok (fixedTypedArray b e 0 n)) := by
    refine .step (.read data.view) ?_
    simp only [Program.bind,instanceCell]
    exact .done
  have convert : Runs δ h (typedArrayConvert realm e (typedValue num)) h (.ok num) := by
    cases num <;> simp only [Element.compatible] at matchType <;>
      simp only [typedArrayConvert,matchType] <;> exact .done
  unfold typedArraySetElement
  apply Runs.bind_normal slots
  apply Runs.bind_normal convert
  apply Runs.bind_normal (data.valid idx inside)
  rw [ite_eq_left rfl,((Index.typed_test _ _).mp idx).2.2.2]
  refine .step (.read data.backing) ?_
  simp only [Program.bind,localBuffer,filled]
  refine .step .resolve (.step .resolve ?_)
  change Runs _ _ (Program.bind
    (do if i * e.size + e.size > xs.length then return ← required none : Program Unit) _) _ _
  rw [ite_eq_right (Nat.not_lt.mpr (data.fits inside))]
  refine .step .agent ?_
  have put : encodeElement δ.host.agent e num δ.host.agent.littleEndian = .done raw := by
    cases num <;> simp only [Element.compatible] at matchType <;>
      simp only [encodeElement,matchType,dite_true] <;> rfl
  simp only [Program.bind,Bind.bind,Option.getD_none,fixedTypedArray,put]
  exact .step (.read data.backing) (.step (.write data.backing) .done)

theorem Local.read (data : Local h r e o b n xs) (idx : typedIndex x = some i)
    (inside : i < n) {raw : Bytes} (hit : (xs.drop (i * e.size)).take e.size = raw)
    (count : raw.length = e.size) :
    Runs δ h (typedArrayGetElement o x) h
      (.ok (typedValue (rawBytesToNumeric e raw δ.host.agent.littleEndian count))) := by
  unfold typedArrayGetElement
  apply Runs.bind_normal (data.valid idx inside)
  refine .step (.read data.view) ?_
  simp only [Program.bind,instanceCell]
  refine .step (.read data.backing) ?_
  simp only [Program.bind,localBuffer,filled]
  refine .step .resolve (.step .resolve (.step .agent ?_))
  change Runs δ h ((decodeElement e
    ((xs.drop (x.intForBits.toNat * e.size)).take e.size) δ.host.agent.littleEndian).bind
    (fun a => .done (typedValue a))) _ _
  rw [((Index.typed_test x i).mp idx).2.2.2,hit,decodeElement,dite_eq_left count]
  exact .done

theorem written {raw : Bytes} {j : Nat} (fit : j + raw.length ≤ xs.length) :
    ((replaceBytes xs j raw).drop j).take raw.length = raw := by
  have count : (xs.take j).length = j := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  rw [replaceBytes,List.append_assoc,← count]
  rw [show xs.take (xs.take j).length = xs.take j by rw [count],List.drop_left,List.take_left]

/-- Every compatible numeric write through [[Set]] changes precisely its
byte range. A subsequent [[Get]] at the same integer key returns the value
given by the corresponding table conversion, for either agent byte order. -/
theorem Local.set_get (data : Local h r e o b n xs)
    {k : Key} {choice : NumericText.Choice} (name : Index.IntegerIndex choice k i)
    (inside : i < n) (matchType : e.compatible num) :
    let agent := (dispatch).host.agent
    let raw := numericToRawBytes agent.nan 0 e num agent.littleEndian matchType
    let ys := replaceBytes xs (i * e.size) raw
    let updated := h.set b (localBuffer r e n ys)
    Runs dispatch h (invoke o (.set k (typedValue num) (.object o))) updated (.ok true) ∧
    Local updated r e o b n ys ∧
      ∃ result, operation r.options (typedValue num) e = .done result ∧
        Runs dispatch updated (get o k) updated (.ok (typedValue result)) := by
  intro agent raw ys updated
  have count : raw.length = e.size := raw_size ..
  have fit : i * e.size + raw.length ≤ xs.length := count.symm ▸ data.fits inside
  have now : Local updated r e o b n ys := by
    refine ⟨data.distinct,?_,Heap.get_set ..,(DataBlocks.replace_length fit).trans data.count⟩
    rw [show updated = _ from rfl,Heap.get_other _ _ _ _ data.distinct,data.view]
  obtain ⟨keyRun,idx⟩ := index name (currentRealm h initial) dispatch h
  obtain ⟨after,_⟩ := index name (currentRealm updated initial) dispatch updated
  have seen : (ys.drop (i * e.size)).take e.size = raw := by
    exact (congrArg (fun len => (ys.drop (i * e.size)).take len) count.symm).trans (written fit)
  refine ⟨?_,now,_,to_bytes r.options agent.nan 0 e num agent.littleEndian matchType,?_⟩
  · apply (StringInstances.invoke_iff data.view (p := typedSet (currentRealm h initial) o k
      (typedValue num) (.object o)) rfl).mpr
    apply Runs.bind_normal keyRun
    simp only [ite_true]
    exact Runs.bind_normal (data.write idx inside matchType _) .done
  · apply (StringInstances.invoke_iff now.view (p := typedGet (currentRealm updated initial) o
      k (.object o)) rfl).mpr
    exact Runs.bind_normal after (now.read idx inside seen count)

end Ecma262.Runtime.TypedConstructors
