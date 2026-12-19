module

public import Ecma262.Runtime.TypedSet.Memory

@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit Buffer Memory
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {src dst : ObjectId} {a b n i : Nat} {t u : Element}

/-- Index i counts transfers. Source and target byte offsets advance
independently. For equal element types both access widths are one,
including Float16, Float32 and Float64. -/
def move (δ : Dispatch) (src dst : ObjectId) (a b : Nat) (t u : Element) (i : Nat) :
    Effect Unit :=
  followed (load δ src (a + i * t.size) t) fun value =>
    store δ dst (b + i * u.size) u value

def transfer (δ : Dispatch) (src dst : ObjectId) (a b : Nat) (t u : Element) (n : Nat) :=
  if t = u then actions (move δ src dst a b .u8 .u8) 0 (n * u.size)
  else actions (move δ src dst a b t u) 0 n

def converted (src dst : ObjectId) (a b : Nat) (t u : Element) (n : Nat) : Program Unit := do
  for k in [:n] do
    let x ← getValueFromBuffer src (a+k*t.size) t true .unordered
    setValueInBuffer dst (b+k*u.size) u x true .unordered

theorem run_converted :
    run δ (converted src dst a b t u n) = actions (move δ src dst a b t u) 0 n := by
  simp only [converted,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Bind.bind,pure]
  apply run_actions
  intro j _ _
  simp only [run_bind,run_load,run_store,run_done,move,ArrayMoves.yielding,followed_assoc]

theorem run_copy :
    run δ (TypedFn.copyBytes src dst a b n false) = actions (move δ src dst a b .u8 .u8) 0 n := by
  simp only [TypedFn.copyBytes,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Bind.bind,pure,Bool.false_eq_true,ite_false]
  apply run_actions
  intro j _ _
  simp only [run_bind,run_load,run_store,run_done,move,ArrayMoves.yielding,followed_assoc,
    Element.size,Nat.mul_one]

def copy (src dst : ObjectId) (a b : Nat) (t u : Element) (n : Nat) : Program Unit :=
  if t == u then TypedFn.copyBytes src dst a b (n * u.size) false
  else converted src dst a b t u n

theorem run_transfer :
    run δ (copy src dst a b t u n) = transfer δ src dst a b t u n := by
  simp only [copy,run_if,run_copy,run_converted,beq_iff_eq,transfer]

theorem positive (t : Element) : 0 < t.size := Buffer.Element.size_pos t

/-- Exactly the draft's byte-index stopping test. -/
theorem before_limit (i n b : Nat) (t : Element) :
    b + i * t.size < b + t.size * n ↔ i < n := by
  rw [Nat.add_lt_add_iff_left,Nat.mul_comm t.size,Nat.mul_lt_mul_right (positive t)]

theorem next_position (a i : Nat) (t : Element) :
    a + (i+1) * t.size = (a + i * t.size) + t.size := by
  rw [Nat.succ_mul,Nat.add_assoc]

theorem move_ok {h f : Heap} :
    move δ src dst a b t u i h f (.ok ()) ↔
      ∃ mid val, Runs δ h (getValueFromBuffer src (a + i*t.size) t true .unordered) mid (.ok val) ∧
        Runs δ mid (setValueInBuffer dst (b + i*u.size) u val true .unordered) f (.ok ()) := by
  simp only [move,followed_ok,←run_store,←run_load,run]

/-- Decoding any element yields a Numeric of exactly its content type.
The content check therefore suffices for every subsequent encode. -/
theorem compatible (same : t.big = u.big) (bytes : Bytes) (little : Bool)
    (size : bytes.length = t.size) :
    u.compatible (rawBytesToNumeric t bytes little size) := by
  cases t <;> simp only [rawBytesToNumeric,Element.compatible,Element.big] at * <;> exact same.symm

theorem conversion (same : t.big = u.big) (bytes : Bytes) (size : bytes.length = t.size)
    (agent : AgentSettings) (cfg : RealmOptions) :
    let x := rawBytesToNumeric t bytes agent.littleEndian size
    let raw := numericToRawBytes agent.nan 0 u x agent.littleEndian (compatible same bytes _ size)
    TypedConstructors.operation cfg (typedValue x) u =
      .done (rawBytesToNumeric u raw agent.littleEndian
        (raw_size agent.nan 0 u x _ (compatible same bytes _ size))) :=
  TypedConstructors.to_bytes cfg agent.nan 0 u _ agent.littleEndian (compatible same bytes _ size)

end Ecma262.Runtime.TypedSet
