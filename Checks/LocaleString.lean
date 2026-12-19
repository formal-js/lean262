import Ecma262.Runtime.LocaleString

namespace Checks.LocaleString
open Ecma262 Ecma262.Runtime Ecma262.Runtime.LocaleString
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem comparison_reserved (r : Realm) (recv that : Value) (extra : List Value) :
    localeCompare r recv (that :: extra) = localeCompare r recv [that] := rfl

theorem case_reserved (r : Realm) (recv : Value) (args : List Value) :
    toLocaleLowerCase r recv args = toLocaleLowerCase r recv [] ∧
    toLocaleUpperCase r recv args = toLocaleUpperCase r recv [] := ⟨rfl,rfl⟩

theorem null_receiver (r : Realm) (args : List Value) :
    localeCompare r .null args = .raise .typeError ∧
    toLocaleLowerCase r .null args = .raise .typeError ∧
    toLocaleUpperCase r .undefined args = .raise .typeError := ⟨rfl,rfl,rfl⟩

theorem comparison_converts_that (r : Realm) (s : JSString) (symbol : SymbolId) :
    localeCompare r (.string s) [.symbol symbol] = .raise .typeError := rfl

theorem comparison_receiver_first (r : Realm) (symbol : SymbolId) (obj : ObjectId) :
    localeCompare r (.symbol symbol) [.object obj] = .raise .typeError := rfl

theorem comparison_equivalent (r : Realm) (x y : JSString) (h : equivalent x y) :
    localeCompare r (.string x) [.string y] = .done (.number .zero) := by
  change Program.done (Value.number (collate r.localeStringPolicy x y)) = _
  rw [canonical_zero _ x y h]

/-- All five canonical equivalence examples in the pinned clause, checked
through the same method for every concrete choice of host locale. -/
theorem examples (r : Realm) :
    localeCompare r (.string (lit "Å")) [.string ⟨[65,0x30a],by decide⟩] =
      .done (.number .zero) ∧
    localeCompare r (.string (lit "Ω")) [.string (lit "Ω")] =
      .done (.number .zero) ∧
    localeCompare r (.string (lit "ṩ")) [.string ⟨[115,0x307,0x323],by decide⟩] =
      .done (.number .zero) ∧
    localeCompare r (.string ⟨[0x1e0b,0x323],by decide⟩) [.string ⟨[0x1e0d,0x307],by decide⟩] =
      .done (.number .zero) ∧
    localeCompare r (.string ⟨[0x1100,0x1161],by decide⟩) [.string (lit "가")] =
      .done (.number .zero) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply comparison_equivalent <;> unfold equivalent <;> decide +kernel

theorem default_not_compatibility :
    ¬ Sort.zero (collate {} (lit "ﬀ") (lit "ff")) := by
  rw [default_ties]
  unfold equivalent
  decide +kernel

theorem infinite_magnitude (x y : JSString) (h : weights {} x < weights {} y) :
    collate {magnitude := fun _ _ => .infinity} x y = .inf true := by
  exact ite_eq_left h

theorem host_ties (x y : JSString) (h : ¬ equivalent x y) :
    collate {sortKey := fun _ => [],negativeTie := fun _ _ => true} x y = .negZero := by
  unfold equivalent at h
  simp [collate,compareKeys,weights,h,Number.negZero]

theorem root_default_lower (s : JSString) :
    caseUnits false .root s = DefaultCase.lowerUnits s := by
  rw [caseUnits,root_lower]; rfl

theorem root_default_upper (s : JSString) :
    caseUnits true .root s = DefaultCase.upperUnits s := by
  rw [caseUnits,root_upper]; rfl

theorem turkic_pair (r : Realm) (δ : Dispatch) (h : Heap) (args : List Value) :
    let locale := {r with localeStringPolicy := {casing := .turkic}}
    Runs δ h (toLocaleLowerCase locale (.string (lit "Iİ")) args) h (.ok (.string (lit "ıi"))) ∧
    Runs δ h (toLocaleUpperCase locale (.string (lit "ıi")) args) h (.ok (.string (lit "Iİ"))) := by
  intro locale
  exact ⟨.step (.string (lit "ıi").property) .done,.step (.string (lit "Iİ").property) .done⟩

theorem turkic_starters_and_above :
    convert false .turkic [] [73,0x323,0x307] = [105,0x323] ∧
    convert false .turkic [] [73,0x301,0x307] = [0x131,0x301,0x307] ∧
    convert false .turkic [] [73,65,0x307] = [0x131,97,0x307] := by decide +kernel

theorem lithuanian_more_above :
    convert false .lithuanian [] [73,0x323,0x301] = [105,0x307,0x323,0x301] ∧
    convert false .lithuanian [] [74,0x323,65,0x301] = [106,0x323,97,0x301] ∧
    convert false .lithuanian [] [0xcc,0xcd,0x128] =
      [105,0x307,0x300,105,0x307,0x301,105,0x307,0x303] := by decide +kernel

theorem lithuanian_after_soft_dotted :
    convert true .lithuanian [] [105,0x323,0x307] = [73,0x323] ∧
    convert true .lithuanian [] [105,0x301,0x307] = [73,0x301,0x307] ∧
    convert true .lithuanian [] [0x1d422,0x307] = [0x1d422] := by decide +kernel

theorem locale_and_default_context :
    convert false .turkic [] [73,0x307,0x3a3] = [105,0x3c2] ∧
    convert false .lithuanian [] [0xd800,0x3a3,0xdc00] = [0xd800,0x3c3,0xdc00] :=
  by decide +kernel

end Checks.LocaleString
