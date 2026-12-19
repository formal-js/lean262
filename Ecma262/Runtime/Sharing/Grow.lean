module

public import Ecma262.Runtime.Sharing.Length
public import Ecma262.Runtime.EnvironmentRecords.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Sharing.Grow
open Memory Buffer DataBlocks

/-- The byte order belongs to the surrounding agent. The length and
capacity are fixed before entry to the retry loop. -/
structure Request where
  block : Nat
  n : Nat
  cap : Nat
  little : Bool

def Request.region (r : Request) : Region := ⟨r.block,0,8⟩
def Request.raw (r : Request) (n : Nat) := encodeLength n r.little
def Request.value (r : Request) (bs : Bytes) := unpack (endian r.little bs)
def Request.read (r : Request) (h : Heap) (n : Nat) :=
  emit h [lengthRead r.block .sc (r.raw n)]
def Request.swap (r : Request) (h : Heap) (n : Nat) :=
  emit h [⟨.rmw r.region (r.raw r.n) (fun _ ys => ys),r.raw n⟩]

variable {r : Request} {h mid final : Heap} {δ : Dispatch} {n k : Nat}
  {out : Outcome (Bytes ⊕ Value)} {bs : Bytes}

theorem Request.size (r : Request) (n : Nat) : (r.raw n).length = 8 :=
  raw_size canonicalNaN 0 .u64 (.bigint n) _ rfl

theorem Request.bound (r : Request) (ok : bs.length = 8) : r.value bs < 2^64 := by
  have fit := unpack_bound (endian r.little bs)
  rw [endian_length,ok] at fit
  exact fit

theorem Request.inverse (r : Request) (ok : bs.length = 8) : r.raw (r.value bs) = bs := by
  rw [Request.raw,encode _ (r.bound ok)]
  exact encode_unpacked r.little bs ok

theorem Request.decode (r : Request) (fit : n < 2^64) : r.value (r.raw n) = n := by
  rw [value,raw,encode _ fit,decode_packed _ _ _ fit]

theorem Request.inj (r : Request) (a : n < 2^64) (b : k < 2^64) :
    r.raw n = r.raw k ↔ n = k :=
  ⟨fun eq => by rw [←r.decode a,eq,r.decode b],congrArg _⟩

def iteration (r : Request) (expected : Bytes) : Program (Bytes ⊕ Value) := do
  let current ← decodeLength expected r.little
  match growthStep current r.n r.cap with
  | .unchanged => return .inr .undefined
  | .invalid => .raise .rangeError
  | .compareExchange delta =>
    reserveBytes delta true
    let observed ← atomicCompareExchangeInSharedBlock (.shared r.block 8) 0 8 expected (r.raw r.n)
    if byteListEqual observed expected then return .inr .undefined
    return .inl observed

/-- The numeric transitions for a single attempt. Only a successful
exchange emits a modifying event. A failed attempt is a fresh read. -/
inductive Attempt (δ : Dispatch) (r : Request) (h : Heap) (n : Nat) :
    Heap → Outcome (Bytes ⊕ Value) → Prop
  | same (equal : r.n = n) : Attempt δ r h n h (.ok (.inr .undefined))
  | invalid (ne : r.n ≠ n) (bad : r.n < n ∨ r.cap < r.n) :
      Attempt δ r h n h (.error (.fault .rangeError))
  | failed (lower : n < r.n) (upper : r.n ≤ r.cap)
      (space : δ.host.canAllocate h (r.n-n) true = false) :
      Attempt δ r h n h (.error (.fault .rangeError))
  | installed (lower : n < r.n) (upper : r.n ≤ r.cap)
      (space : δ.host.canAllocate h (r.n-n) true = true) :
      Attempt δ r h n (r.swap h n) (.ok (.inr .undefined))
  | retry {k : Nat} (lower : n < r.n) (upper : r.n ≤ r.cap)
      (space : δ.host.canAllocate h (r.n-n) true = true)
      (fits : k < 2^64) (diff : k ≠ n) :
      Attempt δ r h n (r.read h k) (.ok (.inl (r.raw k)))

private def Evidence (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.compareExchange range expected payload,res =>
    ∃ chosen : Bytes, chosen.length = range.size ∧
      final = emit h [⟨if chosen = expected then .rmw range payload (fun _ ys => ys)
        else .read range true true,chosen⟩] ∧ res = .ok chosen
  | _,_,_ => True

private theorem exchange {cmd : Command α} (step : Executes δ h cmd final res) :
    Evidence h final cmd res := by
  cases step <;> try exact True.intro
  case compareExchange size _ _ => exact ⟨_,size,rfl,rfl⟩

theorem attempt_of_run (fit : n < 2^64) (run : Runs δ h (iteration r (r.raw n)) final out) :
    Attempt δ r h n final out := by
  unfold iteration Request.raw at run
  rw [roundtrip _ fit] at run
  simp only [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.done,
    Program.bind,growthStep] at run
  by_cases ne : r.n = n
  · rw [ite_eq_left ne] at run
    cases run
    exact .same ne
  rw [ite_eq_right ne] at run
  by_cases ok : r.n < n ∨ r.n > r.cap
  · rw [ite_eq_left ok] at run
    cases run
    exact .invalid ne ok
  rw [ite_eq_right ok] at run
  have le : n < r.n := by omega
  have ge : r.n ≤ r.cap := by omega
  cases run with
  | step alloc rest =>
    obtain ⟨same,rfl⟩ := DataBlocks.evidence alloc
    rw [same] at rest
    cases space : δ.host.canAllocate h (r.n-n) true with
    | false =>
      rw [space] at rest
      cases rest
      exact .failed le ge space
    | true =>
      rw [space] at rest
      cases rest with
      | step cas done =>
        obtain ⟨chosen,size,rfl,rfl⟩ := exchange cas
        by_cases eq : chosen = r.raw n
        · subst chosen
          simp only [Program.bind,byteListEqual,Request.raw,decide_true,ite_true] at done
          cases done
          exact .installed le ge space
        · have no : chosen ≠ encodeLength n r.little := eq
          simp only [Program.bind,byteListEqual,no,decide_false,ite_false] at done
          cases done
          have diff : r.value chosen ≠ n := fun h => eq ((r.inverse size).symm.trans (congrArg _ h))
          have again := Attempt.retry le ge space (r.bound size) diff
          unfold Request.read at again
          rw [r.inverse size] at again
          exact again

theorem run_of_attempt (fit : n < 2^64) (step : Attempt δ r h n final out) :
    Runs δ h (iteration r (r.raw n)) final out := by
  unfold iteration Request.raw
  rw [roundtrip _ fit]
  simp only [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.done,
    Program.bind,growthStep]
  cases step with
  | same eq => rw [ite_eq_left eq]; exact .done
  | invalid ne bad => rw [ite_eq_right ne,ite_eq_left bad]; exact .done
  | failed lower upper space =>
    rw [ite_eq_right (by omega : r.n ≠ n),ite_eq_right (by omega : ¬(r.n < n ∨ r.n > r.cap))]
    refine .step .canAllocate ?_
    rw [space]
    exact .done
  | installed lower upper space =>
    rw [ite_eq_right (by omega : r.n ≠ n),ite_eq_right (by omega : ¬(r.n < n ∨ r.n > r.cap))]
    refine .step .canAllocate ?_
    rw [space]
    refine .step (.compareExchange (chosen := r.raw n) (r.size n) (r.size n) (r.size r.n)) ?_
    simp only [Program.bind,Request.raw,byteListEqual,decide_true,ite_true]
    exact .done
  | @retry k lower upper space fits diff =>
    rw [ite_eq_right (by omega : r.n ≠ n),ite_eq_right (by omega : ¬(r.n < n ∨ r.n > r.cap))]
    refine .step .canAllocate ?_
    rw [space]
    refine .step (.compareExchange (chosen := r.raw k) (r.size k) (r.size n) (r.size r.n)) ?_
    have ne : r.raw k ≠ encodeLength n r.little := mt (r.inj fits fit).mp diff
    simp only [Program.bind,byteListEqual,ne,decide_false,ite_false]
    exact .done

inductive Trace (δ : Dispatch) (r : Request) :
    Heap → Nat → Heap → Outcome Value → Prop
  | stop {h final : Heap} {n : Nat} (step : Attempt δ r h n final (.ok (.inr v))) : Trace δ r h n final (.ok v)
  | abrupt {h final : Heap} {n : Nat} (step : Attempt δ r h n final (.error err)) : Trace δ r h n final (.error err)
  | more {h mid final : Heap} {n k : Nat} (step : Attempt δ r h n mid (.ok (.inl (r.raw k)))) (fit : k < 2^64)
      (tail : Trace δ r mid k final res) : Trace δ r h n final res

theorem repeats_iff (fit : n < 2^64) :
    Repeats δ h (r.raw n) (iteration r) final res ↔ Trace δ r h n final res := by
  constructor
  · intro run
    refine EnvironmentRecords.iterate
      (fun h bs after out => ∀ m, m < 2^64 → bs = r.raw m → Trace δ r h m after out)
      ?_ ?_ ?_ run n fit rfl
    · rintro _ _ _ _ step m bound rfl
      exact .stop (attempt_of_run bound step)
    · rintro _ _ _ _ step m bound rfl
      exact .abrupt (attempt_of_run bound step)
    · rintro _ _ _ _ _ _ step ih m bound rfl
      cases attempt_of_run bound step with
      | retry lower upper space fits diff =>
        exact .more (.retry lower upper space fits diff) fits (ih _ fits rfl)
  · intro trace
    induction trace with
    | stop step => exact .stop (run_of_attempt fit step)
    | abrupt step => exact .abrupt (run_of_attempt fit step)
    | more step fits _ ih => exact .more (run_of_attempt fit step) (ih fits)

end Ecma262.Runtime.Sharing.Grow
