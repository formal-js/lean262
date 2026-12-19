import Ecma262.Runtime.TypedMethods

namespace Checks.TypedMethods
open Ecma262 Ecma262.Runtime Ecma262.Runtime.TypedFn
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable (r : Realm) (δ : Dispatch) {h : Heap} {obj buf : ObjectId}

theorem zero_order : compareNumbers .negZero .zero = Number.one.unaryMinus ∧
    compareNumbers .zero .negZero = .one := by decide

theorem nan_last : compareNumbers .nan (.inf false) = .one ∧
    compareNumbers (.inf false) .nan = Number.one.unaryMinus ∧
    compareNumbers .nan .nan = .zero := by decide

theorem bigint_order {x y : Int} (lt : x < y) :
    compareTypedArrayElements r (.bigint x) (.bigint y) .undefined =
      .done Number.one.unaryMinus := by
  simp [compareTypedArrayElements, lt, pure]

theorem constructor_first (source mapper arg : Value) (items : List Value) :
    fromSource r .null source mapper arg = .raise .typeError ∧
    ofItems r .null items = .raise .typeError := ⟨rfl,rfl⟩

theorem non_object_tag : tag .null = .done .undefined := rfl

theorem negative_offset {n : Int} (neg : n < 0) :
    targetOffset (.finite n) = .raise .rangeError := by simp [targetOffset, neg]

theorem exact_fit (n len : Nat) :
    checkExtent (some n) (len+n) len = .done n := by
  simp [checkExtent, pure]

theorem overflow {n len capacity : Nat} (tooMany : capacity < len+n) :
    checkExtent (some n) capacity len = .raise .rangeError := by
  simp [checkExtent, tooMany]

def viewCell (id : ObjectId) (element : Buffer.Element) : Cell :=
  {base := Ordinary.create none, typedArray := some (fixedTypedArray id element 0 1)}

def detached : Cell := {base := Ordinary.create none, buffer := some {data := none}}
def eightBytes : Cell := {base := Ordinary.create none, buffer := some {
  data := some (.localBytes [0,0,0,0,0,0,0,0]), byteLength := 8, maxByteLength := some 16}}

section
variable {element : Buffer.Element} (view : h.objects obj = some (viewCell buf element))
  (dead : h.objects buf = some detached)

include view

theorem tag_without_buffer_access : Runs δ h (tag (.object obj)) h
    (.ok (.string (typedArrayName element))) := by
  refine .step (.read view) ?_
  exact .done

theorem buffer_without_validation : Runs δ h (TypedFn.buffer (.object obj)) h
    (.ok (.object buf)) := by
  refine .step (.read view) ?_
  exact .done

theorem negative_infinity_immediate (source : Value) :
    Runs δ h (TypedFn.set r (.object obj) source (.number (.inf true))) h
      (.error (.fault .rangeError)) := by
  refine .step (.read view) ?_
  exact .done

include dead

theorem detached_getter (field : TypedWitness → Nat) :
    Runs δ h (measure (.object obj) field) h (.ok (.number .zero)) := by
  refine .step (.read view) ?_
  refine .step (.read view) ?_
  refine .step (.read dead) ?_
  exact .step .resolve .done

theorem detached_before_index_conversion (index : Value) :
    Runs δ h (getAt r (.object obj) index) h (.error (.fault .typeError)) := by
  refine .step (.read view) ?_
  refine .step (.read dead) ?_
  exact .step .resolve .done

theorem positive_infinity_after_validation :
    Runs δ h (TypedFn.set r (.object obj) .null (.number (.inf false))) h
      (.error (.fault .typeError)) := by
  refine .step (.read view) ?_
  refine .step (.read view) ?_
  refine .step (.read dead) ?_
  exact .step .resolve .done
end

section
variable (view : h.objects obj = some (viewCell buf .i64))
  (live : h.objects buf = some eightBytes)
include view live

theorem with_conversion_before_index :
    Runs δ h (replaceAt r (.object obj) (.number (.inf false)) (.number .zero)) h
      (.error (.fault .typeError)) := by
  refine .step (.read view) ?_
  refine .step (.read live) ?_
  refine .step .resolve ?_
  refine .step (.read live) ?_
  exact .step .resolve .done

theorem with_valid_content_bad_index :
    Runs δ h (replaceAt r (.object obj) (.number (.inf false)) (.bigint 0)) h
      (.error (.fault .rangeError)) := by
  refine .step (.read view) ?_
  refine .step (.read live) ?_
  refine .step .resolve ?_
  refine .step (.read live) ?_
  refine .step .resolve ?_
  refine .step (.read view) ?_
  refine .step (.read live) ?_
  exact .step .resolve .done
end

def byteRoundtrip (n : Fin 256) : Memory.Bytes :=
  Buffer.numericToRawBytes canonicalNaN 0 .u8 (.number (Number.ofInt n.val)) true rfl

theorem byte_47 : byteRoundtrip 47 = [47] := by decide
theorem byte_83 : byteRoundtrip 83 = [83] := by decide

def sharedThree (block : Nat) : Cell := {base := Ordinary.create none, buffer := some {
  data := some (.shared block 3), byteLength := 3}}

/-- A candidate memory trace for the overlapping move [0,2) → [1,3).
Both individual reads and writes are unordered, non-tearing byte events.
The second source byte is read before the first overwrites it. -/
theorem overlapping_trace (block : Nat) (existsBuf : h.objects buf = some (sharedThree block)) :
    let first := h.memoryEvents ++ [MemoryEntry.mk (.read ⟨block,1,1⟩ false true) [47]]
    let second := first ++ [MemoryEntry.mk (.write ⟨block,2,1⟩ .unordered true [47]) []]
    let third := second ++ [MemoryEntry.mk (.read ⟨block,0,1⟩ false true) [83]]
    let fourth := third ++ [MemoryEntry.mk (.write ⟨block,1,1⟩ .unordered true [83]) []]
    Runs {δ with host := {}} h (copyBytes buf buf 0 1 2 true)
      {h with memoryEvents := fourth} (.ok ()) := by
  intro first second third fourth
  have event1 : second = first ++ [MemoryEntry.mk (.write ⟨block,2,1⟩ .unordered true
      (byteRoundtrip 47)) []] := by rw [byte_47]
  have event2 : fourth = third ++ [MemoryEntry.mk (.write ⟨block,1,1⟩ .unordered true
      (byteRoundtrip 83)) []] := by rw [byte_83]
  simp only [copyBytes, Std.Legacy.Range.forIn_eq_forIn_range']
  refine .step (.read existsBuf) (.step .resolve (.step .resolve ?_))
  refine .step (.recordRead (chosen := [47]) rfl) (.step .agent ?_)
  refine .step (.read existsBuf) (.step .resolve (.step .resolve (.step .agent ?_)))
  refine .step (response := .ok ()) (h' := {h with memoryEvents := second}) ?_ ?_
  · rw [event1]
    exact .recordWrite rfl
  refine .step (.read existsBuf) (.step .resolve (.step .resolve ?_))
  refine .step (.recordRead (chosen := [83]) rfl) (.step .agent ?_)
  refine .step (.read existsBuf) (.step .resolve (.step .resolve (.step .agent ?_)))
  refine .step (response := .ok ()) (h' := {h with memoryEvents := fourth}) ?_ ?_
  · rw [event2]
    exact .recordWrite rfl
  exact .done

end Checks.TypedMethods
