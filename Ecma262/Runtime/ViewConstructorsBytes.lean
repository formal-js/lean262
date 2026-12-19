module

public import Ecma262.Runtime.ViewConstructorsMethods

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Buffer Memory
open WeakConstructors (enter)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {xs : Bytes} {kind : ViewElement} {num : Numeric} {little : Bool} {t : Element}

theorem width (ok : j + t.size ≤ xs.length) : ((xs.drop j).take t.size).length = t.size := by
  simp [List.length_take,List.length_drop]
  omega

def decoded (xs : Bytes) (j : Nat) (t : Element) (little : Bool) (ok : j + t.size ≤ xs.length) :=
  rawBytesToNumeric t ((xs.drop j).take t.size) little (width ok)

theorem decode (found : h.objects buf = some c) (slot : c.buffer = some b)
    (bytes : b.data = some (.localBytes xs)) (ok : j + t.size ≤ xs.length) :
    Runs δ h (getValueFromBuffer buf j t false .unordered (some little))
      h (.ok (decoded xs j t little ok)) := by
  unfold getValueFromBuffer
  apply Runs.bind_normal (hasSlots found slot)
  rw [bytes]
  refine .step .resolve ?_
  change Runs _ _ (decodeElement t ((xs.drop j).take t.size) little) _ _
  rw [decodeElement,dite_eq_left (width ok)]
  exact .done

def written (agent : AgentSettings) (b : BufferSlots) (xs : Bytes) (j : Nat) (t : Element)
    (num : Numeric) (little : Bool) (ok : t.compatible num) : BufferSlots :=
  {b with data := some (.localBytes
    (replaceBytes xs j (numericToRawBytes agent.nan 0 t num little ok)))}

theorem encode (found : h.objects buf = some c) (slot : c.buffer = some b)
    (bytes : b.data = some (.localBytes xs)) (ok : j + t.size ≤ xs.length)
    (matchType : t.compatible num) :
    let result := written δ.host.agent b xs j t num little matchType
    Runs δ h (setValueInBuffer buf j t num false .unordered (some little))
      (h.set buf {c with buffer := some result}) (.ok ()) := by
  intro result
  unfold setValueInBuffer
  apply Runs.bind_normal (hasSlots found slot)
  rw [bytes]
  refine .step .resolve ?_
  simp only [Program.bind]
  change Runs _ _ (Program.bind (do if j + t.size > xs.length then return ← required none : Program Unit) _) _ _
  rw [ite_eq_right (Nat.not_lt.mpr ok)]
  refine .step .agent ?_
  have put : encodeElement δ.host.agent t num little =
      .done (numericToRawBytes δ.host.agent.nan 0 t num little matchType) := by
    cases num <;> simp only [Element.compatible] at matchType <;>
      simp only [encodeElement,matchType,dite_true] <;> rfl
  simp only [Program.bind,Bind.bind,Option.getD_some,put]
  exact .step (.read found) (.step (.write found) .done)

theorem compatible (r : Realm) (matchType : t.compatible num) :
    Runs δ h (typedArrayConvert r t (typedValue num)) h (.ok num) := by
  cases num <;> simp only [Element.compatible] at matchType <;>
    simp only [typedArrayConvert,matchType] <;> exact .done

def endianFlag (kind : ViewElement) (little : Bool) :=
  if kind.type.size = 1 then true else little

theorem little_flag (r : Realm) (k : ViewElement) (xs : List Value) (i : Nat) (le : Bool)
    (flag : argument xs i = .boolean le) :
    (littleArgument k xs i).toBoolean r.options.web = endianFlag k le := by
  unfold littleArgument endianFlag
  rw [flag]
  split <;> rfl

end Ecma262.Runtime.ViewConstructors
