module

public import Ecma262.Runtime.Uint8Audit.Dispatch

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Uint8
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {δ : Dispatch} {id : ObjectId}
  {alpha : Alphabet} {mode : LastChunkHandling} {v : Value} {err : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

def alphabetName : Alphabet → Value
  | .standard => .string (lit "base64")
  | .url => .string (lit "base64url")

def modeName : LastChunkHandling → Value
  | .loose => .string (lit "loose")
  | .strict => .string (lit "strict")
  | .stopBeforePartial => .string (lit "stop-before-partial")

theorem alphabet (lookup : Runs δ h (get id (key "alphabet")) mid (.ok (alphabetName alpha))) :
    Runs δ h (alphabetOption r id) mid (.ok alpha) := by
  simp only [alphabetOption,getStringOption,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal lookup
  cases alpha <;> exact .done

theorem default_alphabet (lookup : Runs δ h (get id (key "alphabet")) mid (.ok .undefined)) :
    Runs δ h (alphabetOption r id) mid (.ok .standard) := by
  simp only [alphabetOption,getStringOption,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal lookup
  exact .done

theorem options (first : Runs δ h (alphabetOption r id) mid (.ok alpha))
    (last : Runs δ mid (get id (key "lastChunkHandling")) final (.ok (modeName mode))) :
    Runs δ h (decodingOptions r (.object id)) final (.ok (alpha,mode)) := by
  simp only [decodingOptions,getStringOption,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (show Runs δ h (getOptionsObject (.object id)) h (.ok id) from .done)
  apply Runs.bind_normal first
  apply Runs.bind_normal last
  cases mode <;> exact .done

theorem alphabet_abrupt (first : Runs δ h (get id (key "alphabet")) final (.error err)) :
    Runs δ h (decodingOptions r (.object id)) final (.error err) := by
  simp only [decodingOptions,alphabetOption,getStringOption,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (show Runs δ h (getOptionsObject (.object id)) h (.ok id) from .done)
  exact Runs.bind_abrupt first

theorem bad_alphabet (first : Runs δ h (get id (key "alphabet")) final (.ok v))
    (defined : v ≠ .undefined) (wrong : v.kind ≠ .string) :
    Runs δ h (decodingOptions r (.object id)) final (.error (.fault .typeError)) := by
  simp only [decodingOptions,alphabetOption,getStringOption,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (show Runs δ h (getOptionsObject (.object id)) h (.ok id) from .done)
  apply Runs.bind_normal first
  simp [validateStringOption,defined,wrong]
  exact .done

theorem padding (lookup : Runs δ h (get id (key "omitPadding")) mid (.ok v)) :
    Runs δ h (getBooleanOption r id (key "omitPadding") .coerce (.boolean false))
      mid (.ok (some (v.toBoolean r.options.web))) := by
  unfold getBooleanOption
  apply Runs.bind_normal lookup
  by_cases e : v = .undefined
  · subst v; exact .done
  · rw [ite_eq_right e]; exact .done

def defaultObj := ordinaryWithSlots none []

theorem absent (found : h.objects id = some defaultObj) (k : Key) :
    Runs dispatch h (get id k) h (.ok .undefined) :=
  .step (.invoke found (body := ordinaryGet id k (.object id)) rfl
    (.step (.invoke found (body := .done none) rfl .done)
      (.step (.invoke found (body := .done none) rfl .done) .done))) .done

theorem defaults (fresh : h.objects id = none) :
    Runs dispatch h (decodingOptions r .undefined) (h.set id defaultObj) (.ok (.standard,.loose)) := by
  have found := Heap.get_set h id defaultObj
  simp only [decodingOptions,getStringOption,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (show Runs dispatch h (getOptionsObject .undefined)
    (h.set id defaultObj) (.ok id) from .step (.alloc fresh) .done)
  apply Runs.bind_normal (default_alphabet (absent found _))
  apply Runs.bind_normal (absent found _)
  exact .done

end Ecma262.Runtime.Uint8Audit
