import Ecma262.Runtime.AtomicModification
import Ecma262.Runtime.Runner.Certified
import Ecma262.Runtime.DataBlocks.Shared

namespace Checks.AtomicModification
open Ecma262 Runtime Memory Runner Runtime.AtomicModification

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096

def bytes (block : DataBlock) : Cell :=
  {base := Ordinary.create none,buffer := some {data := some block,byteLength := 1}}

def view (buf : ObjectId) : Cell :=
  {base := Ordinary.create none,typedArray := some (fixedTypedArray buf .u8 0 1)}

def initial := DataBlocks.initialized empty 0 1
def allocated := (initial.set ⟨0⟩ (bytes (.shared 0 1))).set ⟨1⟩ (view ⟨0⟩)

def dispatch (δ : Dispatch) := {δ with host := {}}
def region : Region := ⟨0,0,1⟩
def xchg : MemoryEntry := ⟨.rmw region [1] (fun _ y => y),[0]⟩
def miss : MemoryEntry := ⟨.read region true true,[1]⟩
def hit : MemoryEntry := ⟨.rmw region [0] (fun _ y => y),[1]⟩
def plus : MemoryEntry := ⟨.rmw region [1] (atomicArithmetic false .u8 {}),[0]⟩
def afterExchange := DataBlocks.emit allocated [xchg]
def afterMiss := DataBlocks.emit afterExchange [miss]
def afterHit := DataBlocks.emit afterMiss [hit]
def finish := DataBlocks.emit afterHit [plus]
def access : AtomicAccess := ⟨⟨1⟩,fixedTypedArray ⟨0⟩ .u8 0 1,0⟩
def args (expect : Number) := [Value.object ⟨1⟩,.undefined,.number expect,.number .zero]

def call (r : Realm) (m : AtomicMethod) (x : Number) :=
  builtinCall r ⟨2⟩ (.atomics m) .undefined (args x)

variable (δ : Dispatch) (r : Realm)
variable {h : Heap}

theorem valid (obj : h.objects ⟨1⟩ = some (view ⟨0⟩)) (mem : h.objects ⟨0⟩ = some (bytes (.shared 0 1))) :
    Runs (dispatch δ) h (validateAtomicAccessOnIntegerTypedArray r (.object ⟨1⟩) .undefined)
      h (.ok access) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  exact .step (.read mem) (.step .resolve .done)

theorem again (obj : h.objects ⟨1⟩ = some (view ⟨0⟩)) (mem : h.objects ⟨0⟩ = some (bytes (.shared 0 1))) :
    Runs (dispatch δ) h (revalidateAtomicAccess access) h (.ok ()) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  exact .step (.read mem) (.step .resolve (.step .resolve .done))

theorem increment (kind : AtomicModification.Kind) (obj : h.objects ⟨1⟩ = some (view ⟨0⟩))
    (mem : h.objects ⟨0⟩ = some (bytes (.shared 0 1))) :
    Runs (dispatch δ) h (call r kind.method .one)
      (DataBlocks.emit h [⟨.rmw region [1] (kind.modifier .u8 {}),[0]⟩]) (.ok (.number .zero)) := by
  apply (method_iff (r := r) (args := args .one) kind).mpr
  refine ⟨h,access,.number (.ofInt 1),.number .zero,⟨h,h,valid δ r obj mem,.done,again δ obj mem⟩,?_,rfl⟩
  have data : (bytes (.shared 0 1)).buffer = some {data := some (.shared 0 1),byteLength := 1} := rfl
  have eq : Buffer.numericToRawBytes canonicalNaN 0 .u8 (.number (.ofInt 1)) true rfl = [1] := by
    decide +kernel
  apply (shared_iff (t := .u8) (i := 0) (v := .number (.ofInt 1)) (block := 0) (cap := 1) mem data rfl (by decide) rfl).mpr
  refine ⟨[0],rfl,?_,?_⟩
  · rw [←eq];rfl
  · change (Except.ok (Numeric.number .zero) : Outcome Numeric) = .ok (Buffer.rawBytesToNumeric .u8 [0] true rfl)
    exact congrArg (fun n => Except.ok (Numeric.number n)) (show Number.zero = Number.ofInt 0 by decide +kernel)

theorem compare (expect : Number) (n : Int) (bs : Bytes) (entry : MemoryEntry)
    (coercion : atomicCoercion r .u8 (.number expect) = .done (.number (.ofInt n)))
    (bin : Buffer.numericToRawBytes canonicalNaN 0 .u8 (.number (.ofInt n)) true rfl = bs)
    (step : exchange region bs [0] [1] = entry)
    (obj : h.objects ⟨1⟩ = some (view ⟨0⟩)) (mem : h.objects ⟨0⟩ = some (bytes (.shared 0 1))) :
    Runs (dispatch δ) h (call r .compareExchange expect)
      (DataBlocks.emit h [entry]) (.ok (.number .one)) := by
  have prepared : Compared (dispatch δ) r (args expect) h h access
      {data := some (.shared 0 1),byteLength := 1} (.number (.ofInt n)) (.number (.ofInt 0)) := by
    refine ⟨h,_,h,h,valid δ r obj mem,mem,rfl,?_,.done,again δ obj mem⟩
    change Runs _ _ (atomicCoercion r .u8 (.number expect)) _ _
    rw [coercion]
    exact .done
  apply (compare_method_iff (r := r) (args := args expect)).mpr
  refine ⟨h,access,_,_,_,.shared 0 1,prepared,[1],rfl,rfl,?_,by change Value.number Number.one = typedValue (Buffer.rawBytesToNumeric .u8 [1] true rfl); decide +kernel⟩
  apply (compare_iff (block := 0) (i := 0) (n := 1) (cap := 1) (by decide)).mpr
  exact ⟨[1],rfl,encoded_length prepared.compatible.1,encoded_length prepared.compatible.2,
    by rw [← step,← bin];rfl,rfl⟩

theorem mismatch :
    Runs (dispatch δ) afterExchange (call r .compareExchange .zero) afterMiss (.ok (.number .one)) :=
  compare δ r .zero 0 [0] miss rfl (by decide +kernel) rfl rfl rfl

theorem match_expected :
    Runs (dispatch δ) afterMiss (call r .compareExchange .one) afterHit (.ok (.number .one)) :=
  compare δ r .one 1 [1] hit rfl (by decide +kernel) rfl rfl rfl

def setup : Program Unit := do
  let b ← createSharedByteDataBlock 1
  let buf ← alloc (bytes b)
  let _ ← alloc (view buf)

theorem create : Runs (dispatch δ) empty setup allocated (.ok ()) := by
  unfold setup
  have init : Runs (dispatch δ) empty (createSharedByteDataBlock 1) initial (.ok (.shared 0 1)) :=
    (DataBlocks.create_shared 1).mpr ⟨0,rfl,rfl,rfl⟩
  refine init.bind_normal ?_
  exact .step (.alloc (o := ⟨0⟩) rfl) (.step (.alloc (o := ⟨1⟩) rfl) .done)

def program (r : Realm) : Program Value := do
  setup
  let _ ← call r .exchange .one
  let _ ← call r .compareExchange .zero
  let _ ← call r .compareExchange .one
  call r .add .one

theorem execution : Runs (dispatch δ) empty (program r) finish (.ok (.number .zero)) := by
  unfold program
  refine (create δ).bind_normal ?_
  refine (increment δ r .second (h := allocated) rfl rfl).bind_normal ?_
  refine (mismatch δ r).bind_normal ((match_expected δ r).bind_normal ?_)
  exact increment δ r (.arithmetic false) (h := afterHit) rfl rfl

theorem verified : Single.Verified 0 finish :=
  (Single.accepts_iff ..).mp (by decide +kernel)

theorem valid_run : ValidRuns (Single.execution 0 finish)
    (Single.runs (Single.pack (execution δ r))) :=
  verified.joint (execution δ r)

def graph : Execution (Fin 5) := Single.execution 0 finish

/-- Occurrences 1, 2 and 3 are exchange, failed compareExchange and
successful compareExchange. Both comparisons read the first update.
The following add reads the second update. -/
theorem observations :
    Update graph 1 region [0] [1] (fun _ y => y) ∧
    (Read graph 2 region [1] ∧ ¬(graph.event 2).writes ∧ ∀ a, ¬graph.readsFrom a 2) ∧
    Update graph 3 region [1] [0] (fun _ y => y) ∧
    graph.sources 2 = [1] ∧ graph.sources 3 = [1] ∧ graph.sources 4 = [3] ∧
    graph.produced 4 = [1] := by
  have v : graph.Valid := verified.valid
  have composed (i : Fin 5) (rd : (graph.event i).reads) (range : (graph.event i).region = some region) :
      graph.Compose 0 (graph.sources i) (graph.chosen i) := by
    obtain ⟨_,_,reg,h⟩ := v.chosenOk i rd
    cases Option.some.inj (reg.symm.trans range)
    exact h
  refine ⟨⟨⟨trivial,trivial,trivial,rfl,rfl,composed 1 trivial rfl⟩,rfl⟩,
    ⟨⟨trivial,trivial,trivial,rfl,rfl,composed 2 trivial rfl⟩,id,?_⟩,
    ⟨⟨trivial,trivial,trivial,rfl,rfl,composed 3 trivial rfl⟩,rfl⟩,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  rintro a ⟨rd,mem,_⟩
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,s,here,_⟩ := v.chosenOk a rd
  exact ((v.sourcesOk a s rd here).2.2 j 2 hit).1

/-- Reusing the pre-CAS byte as the addend's old value is forbidden. -/
def stale := DataBlocks.emit afterHit [{plus with chosen := [1]}]

theorem stale_rejected : ¬(Single.execution 0 stale).Valid :=
  mt (Sequential.check_iff (Single.one ..)).mpr (by decide +kernel)

end Checks.AtomicModification
