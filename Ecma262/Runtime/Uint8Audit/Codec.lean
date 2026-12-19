module

public import Ecma262.Runtime.Uint8Audit.Options
public import Ecma262.Runtime.Uint8Audit.Read

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Uint8 Memory
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
variable {δ : Dispatch} {r : Realm} {h hw ha hp final : Heap} {o id : ObjectId}
  {alpha : Alphabet} {unpadded : Bool} {recv opts : Value} {bytes : Bytes} {us : Units}

theorem hex_length (bytes : Bytes) : (toHex bytes).length = 2 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons x xs ih =>
    change (hexDigits x ++ toHex xs).length = _
    rw [List.length_append,ih,show (hexDigits x).length = 2 from rfl,List.length_cons]
    omega

def base64Length (unpadded : Bool) (n : Nat) : Nat :=
  if unpadded then (4*n + 2) / 3 else 4 * ((n+2)/3)

theorem base64_length (alpha : Alphabet) (unpadded : Bool) (bytes : Bytes) :
    (toBase64 alpha unpadded bytes).length = base64Length unpadded bytes.length := by
  match bytes with
  | [] | [_] | [_,_] => cases unpadded <;> simp [toBase64,base64Length]
  | x :: y :: z :: xs =>
    rw [toBase64]
    simp only [List.length_cons,base64_length alpha unpadded xs]
    cases unpadded <;> simp only [base64Length,Bool.false_eq_true,↓reduceIte] <;> omega
termination_by structural bytes

private def stringResult (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.string us,out => f = h ∧ ∃ valid : us.length < 2^53, out = .ok ⟨us,valid⟩
  | _,_,_ => True

private theorem resultOf {cmd : Command α} (step : Executes δ h cmd final out) :
    stringResult h final cmd out := by
  cases step <;> try exact True.intro
  case string valid => exact ⟨rfl,valid,rfl⟩

/-- BuildString has a derivation exactly on the representable domain.
The draft gives no encoder-specific abrupt completion for larger outputs. -/
theorem representable :
    (∃ f out, Runs δ h (buildString us) f out) ↔ us.length < 2^53 := by
  constructor
  · rintro ⟨_,_,run⟩
    cases run with
    | step cmd _ =>
      obtain ⟨_,fit,_⟩ := resultOf cmd
      exact fit
  · intro fit
    exact ⟨h,.ok ⟨us,fit⟩,.step (.string fit) .done⟩

theorem hex_domain :
    (∃ f out, Runs δ h (buildString (toHex bytes)) f out) ↔ bytes.length < 2^52 := by
  rw [representable,hex_length]; omega

theorem base64_domain :
    (∃ f out, Runs δ h (buildString (toBase64 alpha unpadded bytes)) f out) ↔
      (if unpadded then bytes.length ≤ 3*2^51-1 else bytes.length ≤ 3*2^51-3) := by
  rw [representable,base64_length]
  cases unpadded <;> simp only [base64Length,Bool.false_eq_true,↓reduceIte] <;> omega

theorem encode_hex (check : Runs δ h (validateUint8Array recv) h (.ok o))
    (get : Runs δ h (getUint8ArrayBytes o) final (.ok bytes))
    (valid : (toHex bytes).length < 2^53) :
    Runs δ h (encodeHex recv) final (.ok (.string ⟨toHex bytes,valid⟩)) := by
  unfold encodeHex
  apply Runs.bind_normal check
  apply Runs.bind_normal get
  exact .step (.string valid) .done

theorem encode_base64 (check : Runs δ h (validateUint8Array recv) h (.ok o))
    (object : Runs δ h (getOptionsObject opts) hw (.ok id))
    (abc : Runs δ hw (alphabetOption r id) ha (.ok alpha))
    (pad : Runs δ ha (getBooleanOption r id (key "omitPadding") .coerce (.boolean false))
      hp (.ok (some unpadded)))
    (get : Runs δ hp (getUint8ArrayBytes o) final (.ok bytes))
    (valid : (toBase64 alpha unpadded bytes).length < 2^53) :
    Runs δ h (encodeBase64 r recv opts) final (.ok (.string ⟨toBase64 alpha unpadded bytes,valid⟩)) := by
  unfold encodeBase64
  apply Runs.bind_normal check
  apply Runs.bind_normal object
  apply Runs.bind_normal abc
  apply Runs.bind_normal pad
  apply Runs.bind_normal get
  exact .step (.string valid) .done

end Ecma262.Runtime.Uint8Audit
