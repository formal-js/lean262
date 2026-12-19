import Ecma262.Runtime.CaseMapping

namespace Checks.CaseMapping
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DefaultCase Ecma262.Grammar.CaseMapping

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem default_upper_sharp_s (δ : Dispatch) (h : Heap) (r : Realm) :
    Runs δ h (toUpperCase r (.string (lit "Straße"))) h (.ok (.string (lit "STRASSE"))) := by
  exact .step (.string (lit "STRASSE").property) .done

theorem default_lower_dotted_i (δ : Dispatch) (h : Heap) (r : Realm) :
    Runs δ h (toLowerCase r (.string (lit "Iİ"))) h
      (.ok (.string ⟨[105,105,775], by decide⟩)) := by
  exact .step (.string (us := [105,105,775]) (by decide)) .done

theorem no_receiver (r : Realm) : toLowerCase r .undefined = .raise .typeError := rfl

theorem final_sigma : lowerUnits (lit "ΟΣ") = (lit "ος").val := by rfl

theorem nonfinal_sigma : lowerUnits (lit "ΟΣΑ") = (lit "οσα").val := by rfl

theorem isolated_sigma : lowerUnits (lit "Σ") = (lit "σ").val := by rfl

/-- U+0345 has both properties. Context matching consumes it without
backtracking, including when there is no other preceding character. -/
theorem overlapping_properties :
    caseIgnorable 0x345 = true ∧ cased 0x345 = true ∧
    lowerFrom false [0x345,0x3a3] = [0x345,0x3c3] ∧
    lowerFrom false [0x391,0x345,0x3a3,0x345] = [0x3b1,0x345,0x3c2,0x345] ∧
    lowerFrom false [0x391,0x3a3,0x345,0x391] = [0x3b1,0x3c3,0x345,0x3b1] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem supplementary_and_lone_surrogates :
    lowerUnits ⟨[0xd800,0xd801,0xdc00,0xdc00],by decide⟩ =
      [0xd800,0xd801,0xdc28,0xdc00] ∧
    upperUnits ⟨[0xd800,0xd801,0xdc28,0xdc00],by decide⟩ =
      [0xd800,0xd801,0xdc00,0xdc00] := ⟨rfl,rfl⟩

theorem context_matches_full_input (xs : List CodePoint) :
    lowerFrom false xs = lowerByContext [] xs := lowerFrom_correct xs []

end Checks.CaseMapping
