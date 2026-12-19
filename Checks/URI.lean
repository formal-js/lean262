import Ecma262.Runtime.URI

namespace Checks.URI
open Ecma262 Ecma262.Runtime Ecma262.Runtime.URI
set_option maxRecDepth 16384

theorem escape_octet (r : Realm) (n : Octet) :
    readOctet r (hexDigit ⟨n.val / 16,by omega⟩) (hexDigit ⟨n.val % 16,by omega⟩) =
      .done n := by
  simp only [readOctet,parseHexOctet,hexPair_inverse]
  rfl

theorem full_keeps_original_case (r : Realm) :
    escapedSegment r reserved.val [50,102] = .done ([37,50,102],2) := by rfl

theorem component_replaces_slash (r : Realm) :
    escapedSegment r [] [50,102] = .done ([47],2) := by rfl

theorem lone_surrogate_fails :
    encodeUnits [] [0xD800] = .error .uriError := by
  rw [encodeUnits]
  rfl

theorem low_surrogate_fails :
    encodeUnits [] [0xDC00] = .error .uriError := by
  rw [encodeUnits]
  rfl

theorem astral_to_escapes :
    encodeUnits [] [0xD83D,0xDE00] = .ok [37, 70, 48, 37, 57, 70, 37, 57, 56, 37, 56, 48] := by
  rw [encodeUnits]
  have done : encodeUnits [] [] = .ok [] := by rw [encodeUnits]
  have count : (UTF16.readHead 0xD83D [0xDE00]).count = 2 := rfl
  simp only [count, List.drop, done]
  rfl

theorem overlong_fails (r : Realm) :
    escapedSegment r [] [67, 48, 37, 56, 48] = .raise .uriError := by rfl

theorem encoded_surrogate_fails (r : Realm) :
    escapedSegment r [] [69, 68, 37, 65, 48, 37, 56, 48] = .raise .uriError := by rfl

theorem missing_percent_fails (r : Realm) :
    escapedSegment r [] [69, 50, 56, 50, 37, 65, 67] = .raise .uriError := by rfl

theorem read_four (r : Realm) (a b : Unit16) (rest : Units) (first : Octet) (more : List Octet)
    (h : readOctet r a b = .done first) (width : leadingOnes first = 4)
    (tail : readMore r 3 rest = .done more) :
    escapedSegment r [] (a :: b :: rest) = multibyteSegment (first :: more) 4 := by
  rw [escapedSegment,h]
  change (if leadingOnes first = 0 then _ else _) = _
  rw [width]
  change (readMore r 3 rest >>= fun xs => multibyteSegment (first :: xs) 4) = _
  rw [tail]
  rfl

theorem continuation_fails (r : Realm) :
    escapedSegment r [] [70, 48, 37, 57, 70, 37, 48, 48, 37, 56, 48] = .raise .uriError := by
  rw [read_four r _ _ _ 240 [159,0,128] (by rfl) (by rfl) (by rfl)]
  have decoded : decodeUTF8 [240,159,0,128] = none := by decide +kernel
  unfold multibyteSegment
  rw [decoded]

theorem invalid_scalar_fails (r : Realm) :
    escapedSegment r [] [70, 52, 37, 57, 48, 37, 56, 48, 37, 56, 48] = .raise .uriError := by
  rw [read_four r _ _ _ 244 [144,128,128] (by rfl) (by rfl) (by rfl)]
  have decoded : decodeUTF8 [244,144,128,128] = none := by decide +kernel
  unfold multibyteSegment
  rw [decoded]

theorem largest_scalar (r : Realm) :
    escapedSegment r [] [70, 52, 37, 56, 70, 37, 66, 70, 37, 66, 70] = .done ([0xDBFF,0xDFFF],11) := by
  rw [read_four r _ _ _ 244 [143,191,191] (by rfl) (by rfl) (by rfl)]
  have decoded : decodeUTF8 [244,143,191,191] = some ⟨0x10FFFF, by decide⟩ := by decide +kernel
  unfold multibyteSegment
  rw [decoded]
  rfl

theorem malformed_hex (r : Realm) (δ : Dispatch) (h : Heap) (o : ObjectId)
    (fresh : h.objects o = none) :
    Runs δ h (escapedSegment r [] [48, 90])
      (h.set o (errorCell (r.errorProto (.native .syntaxError)))) (.error (.fault .uriError)) := by
  exact .step (.alloc fresh) .done

theorem decode_preserves_lone_surrogate (r : Realm) :
    decodeUnits r [] [0xD800] = .done [0xD800] := by
  have done : decodeUnits r [] [] = .done [] := by rw [decodeUnits]; rfl
  rw [decodeUnits,done]
  rfl

theorem symbols_not_coercible (r : Realm) (s : SymbolId) :
    encodeURIComponent r (.symbol s) = .raise .typeError ∧
    decodeURI r (.symbol s) = .raise .typeError := ⟨rfl,rfl⟩


open Ecma262.Grammar

theorem digit_production (u : Unit16) :
    NumericText.digitValue u.val < 16 ↔
      Rule.mk [] [.chars [u.val]] .always ∈ rulesHexDigit := by
  rw [hexDigit_grammar]
  simp [rulesHexDigit]
  omega

/-- Successful specialized parsing yields a derivation in the generated
grammar, under the HexDigits goal with numeric separators disabled. -/
def hex_pair_parse (a b : Unit16) (octet : Octet) (valid : hexPair a b = some octet) :
    Parse {} .HexDigits [.off .Sep] (input [UTF16.single a,UTF16.single b]) := by
  have digits : NumericText.digitValue a.val < 16 ∧ NumericText.digitValue b.val < 16 := by
    simp only [hexPair] at valid
    split at valid
    · assumption
    · contradiction
  let x := input [UTF16.single a]
  let y := input [UTF16.single b]
  refine Derivation.call (part := x ++ y) (ts := [])
    (r := ⟨[],[.call .HexDigits [.pass .Sep],.call .HexDigit []],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := x) (ts := y)
    (r := ⟨[],[.call .HexDigit []],.always⟩) (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := x) (ts := y) ((digit_production a).mp digits.left)
      (by simp) ?_ rfl .done
    exact .chars (ps := [UTF16.single a]) (ts := y) rfl .done
  · refine Derivation.call (part := y) (ts := []) ((digit_production b).mp digits.right)
      (by simp) ?_ rfl .done
    exact .chars (ps := [UTF16.single b]) (ts := []) rfl .done

theorem global_encodes_slash (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (encodeURIComponent r (.string (lit "/"))) h (.ok (.string (lit "%2F"))) := by
  have slash : encodeUnits [] [47] = .ok [37,50,70] := by
    have done : encodeUnits [] [] = .ok [] := by rw [encodeUnits]
    rw [encodeUnits]
    change (do let xs ← encodeUnits [] []; pure ([37,50,70] ++ xs)) = _
    rw [done]
    rfl
  change Runs δ h (do let s ← (do let x ← Program.fromResult (encodeUnits [] [47]); buildString x)
                      return Value.string s) h _
  rw [slash]
  exact .step (.string (by decide)) .done

theorem global_decodes_slash (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (decodeURIComponent r (.string (lit "%2f"))) h (.ok (.string (lit "/"))) := by
  have slash : decodeUnits r [] [37,50,102] = .done [47] := by
    rw [decodeUnits]
    change (do let xs ← decodeUnits r [] []; pure ([47] ++ xs)) = _
    rw [decodeUnits]
    rfl
  change Runs δ h (do let s ← (do let x ← decodeUnits r [] [37,50,102]; buildString x)
                      return Value.string s) h _
  rw [slash]
  exact .step (.string (by decide)) .done

end Checks.URI
