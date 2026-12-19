import Ecma262.Runtime.AnnexStrings

namespace Checks.AnnexStrings
open Ecma262 Ecma262.Runtime Ecma262.Runtime.LegacyString

theorem digit_ne_u (n : URI.Nibble) : URI.hexDigit n ≠ 117 := by
  intro h
  have e : (URI.hexDigit n).val = 117 := congrArg Fin.val h
  simp only [URI.hexDigit] at e
  split at e <;> omega

theorem parse_short (n : URI.Octet) (rest : Units) :
    parseEscape (LegacyString.digits n ++ rest) = some (⟨n.val,by omega⟩,2) := by
  simp only [LegacyString.digits,List.cons_append,List.nil_append,parseEscape,digit_ne_u,↓reduceIte,
    URI.hexPair_inverse]
  rfl

theorem parse_long (u : Unit16) (rest : Units) :
    parseEscape (117 :: (LegacyString.digits ⟨u.val / 256,by omega⟩ ++ LegacyString.digits ⟨u.val % 256,by omega⟩ ++ rest)) =
      some (u,5) := by
  simp only [LegacyString.digits,List.cons_append,List.nil_append,parseEscape,↓reduceIte]
  rw [URI.hexPair_inverse ⟨u.val / 256,by omega⟩,URI.hexPair_inverse ⟨u.val % 256,by omega⟩]
  have h : (⟨256 * (u.val / 256) + (u.val % 256),by omega⟩ : Unit16) = u :=
    Fin.ext (by dsimp; omega)
  exact congrArg (fun x : Unit16 => some (x,5)) h

theorem escape_roundtrip (r : Realm) (xs : Units) :
    unescapeUnits r (xs.flatMap escapeUnit) = .done xs := by
  induction xs with
  | nil => rw [List.flatMap_nil, unescapeUnits]; rfl
  | cons u rest ih =>
    rw [List.flatMap_cons,escapeUnit]
    split
    next h =>
      have ne : u ≠ 37 := by
        rintro rfl
        exact absurd h (by decide)
      rw [List.cons_append,List.nil_append,unescapeUnits]
      simp only [ne,↓reduceIte,ih]
      rfl
    next =>
      split
      · rw [List.cons_append,unescapeUnits]
        simp only [↓reduceIte,parse_short]
        change (do return u :: (← unescapeUnits r (rest.flatMap escapeUnit))) = .done _
        rw [ih]
        rfl
      · rw [List.cons_append,List.cons_append,unescapeUnits]
        simp only [↓reduceIte,parse_long]
        change (do return u :: (← unescapeUnits r (rest.flatMap escapeUnit))) = .done _
        rw [ih]
        rfl

theorem escape_unescape (r : Realm) (δ : Dispatch) (h : Heap) (s : JSString)
    (fits : (s.val.flatMap escapeUnit).length < 2^53) :
    Runs δ h (do legacyUnescape r (← legacyEscape r (.string s))) h (.ok (.string s)) := by
  refine .step (.string fits) ?_
  change Runs δ h (do
    let result ← unescapeUnits r (s.val.flatMap escapeUnit)
    return Value.string (← buildString result)) h (.ok (.string s))
  rw [escape_roundtrip]
  exact .step (.string s.property) .done

theorem escaped_units :
    ([0,15,255,256,0xD800,0xDEAD,0xFFFF] : Units).flatMap escapeUnit =
      literalUnits "%00%0F%FF%u0100%uD800%uDEAD%uFFFF" := by decide +kernel

theorem escaped_punctuation :
    (literalUnits "_@*+-./~!%").flatMap escapeUnit = literalUnits "_@*+-./%7E%21%25" :=
  by decide +kernel

theorem mixed_case_hex :
    parseEscape (literalUnits "udEaD") = some (0xDEAD,5) := by decide

theorem uppercase_U_ignored : parseEscape (literalUnits "U1234") = none := by decide
theorem incomplete_escape : parseEscape (literalUnits "u123") = none := by decide
theorem no_separator : parseEscape (literalUnits "u0_00") = none := by decide

theorem malformed_resumes (r : Realm) (δ : Dispatch) (h : Heap) (err : ObjectId)
    (fresh : h.objects err = none) :
    Runs δ h (unescapeUnits r [37,37,52,49])
      (h.set err (errorCell (r.errorProto (.native .syntaxError)))) (.ok [37,65]) := by
  have nil : unescapeUnits r [] = .done [] := by rw [unescapeUnits]; rfl
  have ok : unescapeUnits r [37,52,49] = .done [65] := by
    rw [unescapeUnits]
    change (do return (65 : Unit16) :: (← unescapeUnits r [])) = _
    rw [nil]
    rfl
  rw [unescapeUnits,ok]
  exact .step (.alloc fresh) .done

theorem null_receiver (r : Realm) (op : LegacyStringMethod) (args : List Value) :
    legacyStringMethod r op .null args = .raise .typeError := by cases op <;> rfl

theorem escape_symbol (r : Realm) (sym : SymbolId) :
    legacyEscape r (.symbol sym) = .raise .typeError ∧
    legacyUnescape r (.symbol sym) = .raise .typeError := ⟨rfl,rfl⟩

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

theorem negative_start_omitted_length (r : Realm) :
    legacyStringMethod r .substr (.string (lit "abc")) [.number (.unaryMinus .one)] =
      .done (.string (lit "c")) := rfl

theorem split_surrogate (r : Realm) :
    legacyStringMethod r .substr (.string ⟨[0xD800,0xDC00],by decide⟩)
      [.number .zero,.number .one] = .done (.string ⟨[0xD800],by decide⟩) := rfl

theorem negative_length (r : Realm) :
    legacyStringMethod r .substr (.string (lit "abc")) [.number .one,.number (.inf true)] =
      .done (.string JSString.empty) := rfl

theorem length_still_coerced (r : Realm) (sym : SymbolId) :
    legacyStringMethod r .substr (.string JSString.empty) [.number (.inf false),.symbol sym] =
      .raise .typeError := rfl

theorem link_quotes (r : Realm) (δ : Dispatch) (h : Heap) :
    Runs δ h (legacyStringMethod r .link (.string (lit "<&")) [.string (lit "\"&\"")]) h
      (.ok (.string (lit "<a href=\"&quot;&&quot;\"><&</a>"))) := by
  refine .step (.string (lit "<a").property) ?_
  refine .step (.string (lit "&quot;&&quot;").property) ?_
  refine .step (.string (lit "<a href=\"&quot;&&quot;\"").property) ?_
  refine .step (.string (lit "<a href=\"&quot;&&quot;\">").property) ?_
  refine .step (.string (lit "<a href=\"&quot;&&quot;\"><&").property) ?_
  exact .step (.string (lit "<a href=\"&quot;&&quot;\"><&</a>").property) .done

theorem fixed_ignores_arg (r : Realm) (δ : Dispatch) (h : Heap) (sym : SymbolId) :
    Runs δ h (legacyStringMethod r .fixed (.string (lit "x")) [.symbol sym]) h
      (.ok (.string (lit "<tt>x</tt>"))) := by
  refine .step (.string (lit "<tt").property) ?_
  refine .step (.string (lit "<tt>").property) ?_
  refine .step (.string (lit "<tt>x").property) ?_
  exact .step (.string (lit "<tt>x</tt>").property) .done

end Checks.AnnexStrings
