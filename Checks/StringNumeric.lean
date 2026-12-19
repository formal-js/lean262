import Ecma262.Grammar.StringNumeric

namespace Checks.StringNumeric
open Ecma262 Ecma262.Grammar

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 1600000

abbrev Matched (nt : NT) (args : List Argument) (ps : Source) :=
  ∀ {env more} (rest) {finish}, Derivation {} (productions {}) env more rest finish →
    Derivation {} (productions {}) env (.call nt args :: more) (input ps ++ rest) finish

def oneDigit (args : List Argument) (c : CodePoint) (allowed :
    Rule.mk [] [.chars [c.val]] .always ∈ rulesDecimalDigit) : Matched .DecimalDigits args [c] := by
  intro env more rest finish next
  refine Derivation.call (part := input [c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := input [c]) (ts := rest)
    (r := ⟨[],[.chars [c.val]],.always⟩) allowed (by simp) ?_ rfl .done
  exact .chars (ps := [c]) rfl .done

def blank : RuntimeParse .StringNumericLiteral JSString.empty := by
  exact Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def tab : Matched .StrWhiteSpace [] [9] := by
  intro env more rest finish next
  refine Derivation.call (part := input [9]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := input [9]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  exact Derivation.call (part := input [9]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [9]) rfl .done) rfl .done

def padded : JSString := ⟨[9,43,49,9],by decide⟩

def signedPadded : RuntimeParse .StringIntegerLiteral padded := by
  refine Derivation.call (part := input [9,43,49,9]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .take (tab (input [43,49,9]) ?_)
  refine Derivation.call (part := input [43,49]) (ts := input [9]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.take (tab [] .done))
  refine Derivation.call (part := input [43,49]) (ts := input [9]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := [43]) rfl ?_) rfl .done
  exact oneDigit _ 49 (.tail _ (.head _)) (input [9]) .done

def hex : JSString := ⟨[48,120,65],by decide⟩

def hexProduction : Matched .NonDecimalIntegerLiteral [.off .Sep] [48,120,65] := by
  intro env more rest finish next
  refine Derivation.call (part := input [48,120,65]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  refine Derivation.call (part := input [48,120,65]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [48,120]) rfl ?_) rfl .done
  refine Derivation.call (part := input [65]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [65]) (ts := rest)
    (r := ⟨[],[.chars [65]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by simp) (.chars (ps := [65]) rfl .done) rfl .done

def hexInteger : RuntimeParse .StringIntegerLiteral hex := by
  refine Derivation.call (part := input [48,120,65]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.skip ?_) rfl .done
  exact Derivation.call (part := input [48,120,65]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (hexProduction [] .done) rfl (.skip .done)

def hexNumber : RuntimeParse .StringNumericLiteral hex := by
  refine Derivation.call (part := input [48,120,65]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.skip ?_) rfl .done
  exact Derivation.call (part := input [48,120,65]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (hexProduction [] .done) rfl (.skip .done)

def negZero : JSString := ⟨[45,48],by decide⟩

def zeroProduction : RuntimeParse .StringNumericLiteral negZero := by
  refine Derivation.call (part := input [45,48]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.skip ?_) rfl .done
  refine Derivation.call (part := input [45,48]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  refine Derivation.call (part := input [45,48]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.chars (ps := [45]) rfl ?_) rfl .done
  exact Derivation.call (part := input [48]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
    (oneDigit _ 48 (.head _) [] (.skip .done)) rfl .done

def tenth : JSString := ⟨[45,46,49,101,43,49],by decide⟩

def negativeOne : RuntimeParse .StringNumericLiteral tenth := by
  refine Derivation.call (part := input [45,46,49,101,43,49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.skip ?_) rfl .done
  refine Derivation.call (part := input [45,46,49,101,43,49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  refine Derivation.call (part := input [45,46,49,101,43,49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.chars (ps := [45]) rfl ?_) rfl .done
  refine Derivation.call (part := input [46,49,101,43,49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.chars (ps := [46]) rfl ?_) rfl .done
  refine oneDigit _ 49 (.tail _ (.head _)) (input [101,43,49]) (.take ?_)
  refine Derivation.call (part := input [101,43,49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [101]) (ts := input [43,49]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [101]) rfl .done) rfl ?_
  exact Derivation.call (part := input [43,49]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp)
    (.chars (ps := [43]) rfl (oneDigit _ 49 (.tail _ (.head _)) [] .done)) rfl .done

def infinity : JSString := ⟨[43,73,110,102,105,110,105,116,121],by decide⟩

def positiveInfinity : RuntimeParse .StringNumericLiteral infinity := by
  refine Derivation.call (part := input [43,73,110,102,105,110,105,116,121]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.skip ?_) rfl .done
  refine Derivation.call (part := input [43,73,110,102,105,110,105,116,121]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.skip .done)
  refine Derivation.call (part := input [43,73,110,102,105,110,105,116,121]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.chars (ps := [43]) rfl ?_) rfl .done
  exact Derivation.call (part := input [73,110,102,105,110,105,116,121]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp)
    (.chars (ps := [73,110,102,105,110,105,116,121]) rfl .done) rfl .done

variable (up : NumericText.Choice)

theorem empty_agrees : StringToNumber up JSString.empty (NumericText.stringToNumber up JSString.empty) :=
  .parsed blank rfl

theorem padded_one : StringToBigInt padded (some 1) := .parsed signedPadded rfl
theorem signed_agrees : StringToBigInt padded (NumericText.stringToBigInt padded) :=
  .parsed signedPadded rfl

theorem hex_bigint : StringToBigInt hex (some 10) := .parsed hexInteger rfl
theorem hex_agrees : StringToBigInt hex (NumericText.stringToBigInt hex) :=
  .parsed hexInteger rfl

theorem hex_number : StringToNumber up hex (Number.ofInt 10) := .parsed hexNumber rfl
theorem hex_number_agrees : StringToNumber up hex (NumericText.stringToNumber up hex) :=
  .parsed hexNumber rfl

theorem minus_zero : StringToNumber up negZero Number.negZero := .parsed zeroProduction rfl
theorem minus_zero_agrees : StringToNumber up negZero (NumericText.stringToNumber up negZero) :=
  .parsed zeroProduction rfl

theorem exponent_one : StringToNumber up tenth (Number.finite true ⟨1023*2^52,by decide⟩) :=
  .parsed negativeOne (by
    let mv : DecimalMV := ⟨[49],0⟩
    change some (mv.round up).unaryMinus = _
    rw [DecimalMV.round_short up mv (by simp [DecimalMV.Valid,mv]) (by decide)]
    dsimp only [mv]
    rfl)

theorem exponent_agrees : StringToNumber up tenth (NumericText.stringToNumber up tenth) :=
  .parsed negativeOne rfl

theorem infinity_value : StringToNumber up infinity (.inf false) := .parsed positiveInfinity rfl
theorem infinity_agrees : StringToNumber up infinity (NumericText.stringToNumber up infinity) :=
  .parsed positiveInfinity rfl

end Checks.StringNumeric
