module

public import Ecma262.Runtime.Sharing.Standard
public import Ecma262.Runtime.DataBlocks.Shared

@[expose] public section

namespace Ecma262.Runtime.Sharing.Allocation
open Memory Buffer DataBlocks

variable {δ : Dispatch} {h after final : Heap} {obj : ObjectId} {n cap i : Nat}
  {c : Cell} {s : BufferSlots}

/-- The SetValueInBuffer signature (draft line 45631) only takes
an object in its first position. AllocateSharedArrayBuffer instead
passes the result of CreateSharedByteDataBlock(8) at line 45976.
Keep the two argument types disjoint even if their IDs coincide. -/
abbrev Argument := ObjectId ⊕ DataBlock

def objectArgument : Argument → Option ObjectId
  | .inl o => some o
  | .inr _ => none

def call (o : ObjectId) (length : Nat) : Program Unit :=
  setValueInBuffer o 0 .u64 (.bigint length) true .sc

def strict (a : Argument) (length : Nat) : Program Unit := do
  call (← required (objectArgument a)) length

theorem type_mismatch (b : DataBlock) (n : Nat) :
    ¬ Runs δ h (strict (.inr b) n) final out := by
  intro run
  rcases Conventions.question_iff.mp run with ⟨_,_,bad,_⟩|⟨_,bad,_⟩ <;>
    exact EnvironmentRecords.no_required bad

/-- Existing runtime interpretation. The second case operates on the
bytes of the length block without manufacturing an ECMAScript wrapper. -/
def direct (a : Argument) (length : Nat) : Program Unit :=
  match a with
  | .inl o => call o length
  | .inr b => setSharedLength b length

def entry (δ : Dispatch) (i n : Nat) : MemoryEntry :=
  ⟨.write ⟨i,0,8⟩ .sc true (encodeLength n δ.host.agent.littleEndian),[]⟩

theorem direct_iff :
    Runs δ h (direct (.inr (.shared i 8)) n) final out ↔
      final = emit h [entry δ i n] ∧ out = .ok () := by
  constructor
  · intro run
    cases run with
    | step agent tail =>
      obtain ⟨rfl,rfl⟩ := local_step agent
      cases tail with
      | step record done =>
        obtain ⟨_,rfl,rfl⟩ := evidence record
        cases done
        exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step .agent (.step (.recordWrite (raw_size canonicalNaN 0 .u64 (.bigint n) _ rfl)) .done)

/-- Every buffer object referring to this block has exactly the same
write effect and completion as the direct interpretation. This result
does not imply that the draft supplied an object at the call site. -/
theorem wrapper_iff (live : h.objects obj = some c) (slots : c.buffer = some s)
    (data : s.data = some (.shared i 8)) :
    Runs δ h (call obj n) final out ↔
      Runs δ h (direct (.inr (.shared i 8)) n) final out := by
  rw [direct_iff]
  constructor
  · intro run
    cases run with
    | step get rest =>
      obtain ⟨cell,read,rfl,rfl⟩ := local_step get
      cases Option.some.inj (read.symm.trans live)
      simp only [Program.bind,slots] at rest
      cases rest with
      | step resolve tail =>
        obtain ⟨rfl,rfl⟩ := evidence resolve
        simp only [Program.bind,data] at tail
        cases tail with
        | step resolve agent =>
          obtain ⟨rfl,rfl⟩ := evidence resolve
          cases agent with
          | step info event =>
            obtain ⟨rfl,rfl⟩ := local_step info
            cases event with
            | step record done =>
              obtain ⟨_,rfl,rfl⟩ := evidence record
              cases done
              exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    refine .step (.read live) ?_
    simp only [Program.bind,slots]
    refine .step .resolve ?_
    simp only [Program.bind,data]
    exact .step .resolve (.step .agent (.step
      (.recordWrite (raw_size canonicalNaN 0 .u64 (.bigint n) _ rfl)) .done))

def growable (store : Argument → Nat → Program Unit) (r : Realm) (ctor : ObjectId)
    (length maximum : Nat) : Program ObjectId := do
  if length > maximum then return ← .raise .rangeError
  let obj ← ordinaryCreateFromConstructor r ctor Realm.sharedArrayBufferProto
    (bufferSlotNames true true)
  let block ← createSharedByteDataBlock maximum
  let slots : BufferSlots := {data := some block}
  initializeBuffer obj slots ["ArrayBufferData"]
  let lengthBlock ← createSharedByteDataBlock 8
  store (.inr lengthBlock) length
  initializeBuffer obj {slots with byteLengthBlock := some lengthBlock,maxByteLength := some maximum}
    ["ArrayBufferByteLengthData","ArrayBufferMaxByteLength"]
  return obj

theorem implementation (r : Realm) (ctor : ObjectId) (length maximum : Nat) :
    allocateSharedArrayBuffer r ctor length (some maximum) =
      growable direct r ctor length maximum := by
  unfold allocateSharedArrayBuffer growable
  by_cases tooBig : length > maximum <;> simp [tooBig] <;> rfl

theorem split {p : Program α} {k : α → Program β}
    (run : Runs δ h (Program.bind p k) final (.ok v)) :
    ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) final (.ok v) := Conventions.bind_ok_split run

theorem strict_no_normal (r : Realm) (ctor : ObjectId) :
    ¬ Runs δ h (growable strict r ctor n cap) final (.ok obj) := by
  intro run
  unfold growable at run
  split at run
  · cases run
  obtain ⟨_,_,_,rest⟩ := split run
  obtain ⟨_,_,_,rest⟩ := split rest
  obtain ⟨_,_,_,rest⟩ := split rest
  obtain ⟨_,_,_,rest⟩ := split rest
  obtain ⟨_,_,bad,_⟩ := split rest
  exact type_mismatch _ _ bad

def assign (h : Heap) (obj : ObjectId) (cell : Cell) (slots : BufferSlots)
    (names : List String) := h.set obj {cell.initializeSlots names with buffer := some slots}

theorem assign_iff (names : List String) :
    Runs δ h (initializeBuffer obj s names) final out ↔
      ∃ c, h.objects obj = some c ∧ final = assign h obj c s names ∧ out = .ok () := by
  constructor
  · intro run
    cases run with
    | step get rest =>
      obtain ⟨cell,read,rfl,rfl⟩ := local_step get
      cases rest with
      | step write done =>
        obtain ⟨rfl,rfl⟩ := local_step write
        cases done
        exact ⟨_,read,rfl,rfl⟩
  · rintro ⟨c,live,rfl,rfl⟩
    exact .step (.read live) (.step (.write live) .done)

theorem created (run : Runs δ h (createSharedByteDataBlock n) final (.ok b)) :
    ∃ i, h.sharedBlocks i = none ∧ final = initialized h i n ∧ b = .shared i n := by
  have ok := (create_shared n).mp run
  split at ok
  · simpa using ok
  · cases ok.2

theorem holds (msg : Payload) (data : h.sharedBlocks msg.data = some msg.capacity)
    (other : ∀ j, msg.lengthBlock = some j → h.sharedBlocks j = some 8) : msg.Holds h := by
  intro k v slot
  unfold Payload.size at slot
  split at slot
  · rename_i eq
    cases eq; cases slot; exact data
  split at slot
  · rename_i eq
    cases slot
    exact other k eq
  · contradiction

theorem fixed (run : Runs δ h (allocateSharedArrayBuffer realm ctor n none) final (.ok obj)) :
    ∃ msg : Payload, msg.capacity = n ∧ msg.lengthBlock = none ∧ msg.Available final obj := by
  unfold allocateSharedArrayBuffer at run
  simp only [Option.any_none,Bool.false_eq_true,ite_false] at run
  obtain ⟨_,o,_,tail⟩ := split run
  obtain ⟨_,_,create,tail⟩ := split tail
  obtain ⟨d,_,rfl,rfl⟩ := created create
  obtain ⟨_,_,init,tail⟩ := split tail
  obtain ⟨_,_,rfl,_⟩ := (assign_iff _).mp init
  obtain ⟨_,_,install,tail⟩ := split tail
  obtain ⟨_,_,rfl,_⟩ := (assign_iff _).mp install
  cases tail
  refine ⟨⟨d,n,none,by simp⟩,rfl,rfl,holds _ ?_ (by intros; contradiction),_,
    Heap.get_set _ _ _,rfl⟩
  exact fresh_id _ d n

/-- A successful allocation using the direct interpretation is a
publishable payload. Its final event initializes the distinct length
block in the allocating agent's byte order. -/
theorem allocated (run : Runs δ h (allocateSharedArrayBuffer realm ctor n (some cap))
    final (.ok obj)) :
    n ≤ cap ∧ ∃ (msg : Payload) (i : Nat) (es : List MemoryEntry), msg.capacity = cap ∧ msg.lengthBlock = some i ∧
      msg.Available final obj ∧ final.memoryEvents = es ++ [entry δ i n] := by
  rw [implementation] at run
  unfold growable at run
  split at run
  · cases run
  rename_i ok
  refine ⟨by omega,?_⟩
  obtain ⟨prior,o,_,tail⟩ := split run
  obtain ⟨_,_,create,tail⟩ := split tail
  obtain ⟨d,_,rfl,rfl⟩ := created create
  obtain ⟨temp,_,init,tail⟩ := split tail
  obtain ⟨cell,_,eq,_⟩ := (assign_iff _).mp init
  have data : temp.sharedBlocks d = some cap := by rw [eq]; exact fresh_id prior d cap
  obtain ⟨_,_,length,tail⟩ := split tail
  obtain ⟨i,fresh,rfl,rfl⟩ := created length
  have ne : d ≠ i := by intro same; subst i; rw [fresh] at data; contradiction
  obtain ⟨_,_,store,tail⟩ := split tail
  obtain ⟨rfl,_⟩ := direct_iff.mp store
  obtain ⟨_,_,install,tail⟩ := split tail
  obtain ⟨_,_,rfl,_⟩ := (assign_iff _).mp install
  cases tail
  refine ⟨⟨d,cap,some i,by simp [Ne.symm ne]⟩,i,(initialized temp i 8).memoryEvents,rfl,rfl,
    ⟨holds _ ?_ ?_,_,Heap.get_set _ _ _,rfl⟩,rfl⟩
  · exact (old_id temp i 8 d ne).trans data
  · intro j e
    cases e
    exact fresh_id temp i 8

/-- Literal signature-checked interpretation of the draft, including
the fixed case which does not reach the mismatched call. -/
def draft (realm : Realm) (ctor : ObjectId) (length : Nat)
    (maxLength : Option Nat := none) : Program ObjectId :=
  match maxLength with
  | none => allocateSharedArrayBuffer realm ctor length none
  | some k => growable strict realm ctor length k

/-- Both readings have the same behavior up to the ill-typed call,
including any prototype getter effects and either allocation failure. -/
theorem prefix_agrees {first second : Argument → Nat → Program Unit}
    (unavailable : ∀ b {h final out}, ¬ Runs δ h (first (.inr b) n) final out)
    (run : Runs δ h (growable first realm ctor n cap) final out) :
    Runs δ h (growable second realm ctor n cap) final out := by
  unfold growable at *
  split at run
  · rename_i bad
    rw [ite_eq_left bad]
    exact run
  rename_i fits
  rw [ite_eq_right fits]
  rcases Conventions.question_iff.mp run with ⟨_,_,run,rest⟩|⟨_,bad,rfl⟩
  case inr => exact bad.bind_abrupt
  refine run.bind_normal ?_
  rcases Conventions.question_iff.mp rest with ⟨_,_,run,rest⟩|⟨_,bad,rfl⟩
  case inr => exact bad.bind_abrupt
  refine run.bind_normal ?_
  rcases Conventions.question_iff.mp rest with ⟨_,_,run,rest⟩|⟨_,bad,rfl⟩
  case inr => exact bad.bind_abrupt
  refine run.bind_normal ?_
  rcases Conventions.question_iff.mp rest with ⟨_,_,run,rest⟩|⟨_,bad,rfl⟩
  case inr => exact bad.bind_abrupt
  refine run.bind_normal ?_
  rcases Conventions.question_iff.mp rest with ⟨_,_,bad,_⟩|⟨_,bad,_⟩ <;>
    exact False.elim (unavailable _ bad)

theorem draft_preserved {maximum : Option Nat}
    (run : Runs δ h (draft realm ctor n maximum) final out) :
    Runs δ h (allocateSharedArrayBuffer realm ctor n maximum) final out := by
  cases maximum with
  | none => exact run
  | some cap =>
    rw [implementation]
    exact prefix_agrees (first := strict) (fun b => type_mismatch b n) run

end Ecma262.Runtime.Sharing.Allocation
