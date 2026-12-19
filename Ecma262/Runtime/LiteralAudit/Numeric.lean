module

public import Ecma262.Runtime.LiteralAudit.Decimal

@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar NumericText StringNumeric
open SourceAgreement.Localization
open SourceAgreement.Localization.Numerals

/-- Binary, octal and hexadecimal integer prefixes and positional MVs. -/
inductive RadixMV : List Nat → Nat → Prop
  | form (base : PrefixGrammar nt b lower upper) (mark : d = lower ∨ d = upper)
      (valid : ∀ x ∈ removeSeparators tail, x ∈ b.codes) (ne : removeSeparators tail ≠ []) :
      RadixMV (48::d::tail) (numeralValue b.radix.val (removeSeparators tail))

theorem RadixMV.scanner (form : RadixMV ds n) :
    nonDecimal (removeSeparators ds) = some n := by
  cases form with
  | form base mark valid ne =>
    obtain ⟨plain,scan⟩ := base.marker mark
    have d := plain _ (.tail _ (.head _))
    rw [remove_cons (by decide),remove_cons d.2.2,scan,digits_mv _ valid ne]

theorem radix_mv (h : Read c .NonDecimalIntegerLiteral sep ds xs) :
    ∃ n, RadixMV ds n := by
  obtain ⟨b,ne,d,tail,_,rfl,mark,_,digits⟩ := radixShape h
  obtain ⟨v,nonempty⟩ := base_codes digits
  cases b with
  | dec => contradiction
  | binary => exact ⟨_,.form .binary mark v nonempty⟩
  | octal => exact ⟨_,.form .octal mark v nonempty⟩
  | hex => exact ⟨_,.form .hex mark v nonempty⟩

theorem legacy_mv (valid : Oct ds) :
    readDigits Base.octal.radix (removeSeparators (48 :: ds)) =
      some (numeralValue 8 (48 :: ds)) := by
  have codes : ∀ d ∈ 48::ds, d ∈ Base.octal.codes := by
    intro d m
    rcases List.mem_cons.mp m with rfl | m
    · decide
    have := valid _ m
    simp [Base.codes]
    omega
  have clean : removeSeparators (48 :: ds) = 48 :: ds := by
    apply List.filter_eq_self.mpr
    intro d m
    exact bne_iff_ne.mpr (not_separator _ (codes d m))
  rw [clean]
  exact digits_mv .octal codes (by simp)

/-- NumericValue (draft lines 17410–17450). This describes the value
for the entire spelling, not just a prefix. Only unsuffixed decimal
literals feed RoundMVResult. All BigInts use the unrounded MV. -/
inductive NumericMeaning : List Nat → (Choice → Value) → Prop
  | decimal (shape : DecimalForm ds mv) :
      NumericMeaning ds (fun up => .number (mv.round up))
  | decimalBig (valid : DecimalMV.Valid (removeSeparators ds)) (ne : removeSeparators ds ≠ []) :
      NumericMeaning (ds ++ [110]) (fun _ => .bigint (DecimalMV.value (removeSeparators ds)))
  | nonDecimal (shape : RadixMV ds n) :
      NumericMeaning ds (fun _ => .number (Number.ofInt n))
  | nonDecimalBig (shape : RadixMV ds n) :
      NumericMeaning (ds ++ [110]) (fun _ => .bigint n)
  | legacy (valid : Oct ds) (ne : ds ≠ []) :
      NumericMeaning (48 :: ds) (fun _ => .number (Number.ofInt (numeralValue 8 (48::ds))))

theorem numeric (h : Read c .NumericLiteral Lexical.clear ds xs) :
    ∃ value, NumericMeaning ds value ∧ ∀ choice,
      numericValue choice (make .NumericLiteral Lexical.clear ds xs) = some (value choice) := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesNumericLiteral at m
  simp only [rulesNumericLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,rfl,sub⟩ := b.only (noArgs ..)
    obtain ⟨mv,shape⟩ := decimal_form sub
    refine ⟨_,.decimal shape,fun choice => ?_⟩
    change (decimalNumber choice (removeSeparators (make _ _ _ _).text)).bind
      (fun n => some (Value.number n)) = _
    rw [text sub,shape.scanner]
    rfl
  · obtain ⟨_,rfl,sub⟩ := b.only (noArgs ..)
    obtain ⟨a,rfl,form⟩ := big sub
    obtain ⟨ok,ne⟩ := decimal_codes form.symbols form.leading
    refine ⟨_,.decimalBig ok ne,fun choice => ?_⟩
    change (readDigits decimal (removeSeparators (make _ _ _ _).text).dropLast).bind
      (fun n => some (Value.bigint n)) = _
    rw [text sub,remove_append,show removeSeparators [110] = [110] from rfl,
      List.dropLast_concat,read_decimal _ ok ne]
    rfl
  · obtain ⟨_,rfl,sub⟩ := b.only (enabled ..)
    obtain ⟨n,form⟩ := radix_mv sub
    refine ⟨_,.nonDecimal form,fun choice => ?_⟩
    change (nonDecimal (removeSeparators (make _ _ _ _).text)).bind
      (fun n => some (Value.number (Number.ofInt n))) = _
    rw [text sub,form.scanner]
    rfl
  · obtain ⟨_,_,_,_,rfl,rfl,sub,t⟩ := b.call (enabled ..)
    obtain ⟨rfl,rfl⟩ := t.endN
    obtain ⟨n,form⟩ := radix_mv sub
    refine ⟨_,.nonDecimalBig form,fun choice => ?_⟩
    change (nonDecimal (removeSeparators (make _ _ _ _).text)).bind
      (fun n => some (Value.bigint n)) = _
    rw [text sub,form.scanner]
    rfl
  · obtain ⟨_,rfl,sub⟩ := b.only (noArgs ..)
    obtain ⟨tail,eq,ne,oct,_⟩ := octalShape true sub
    change ds = 48 :: tail at eq
    subst ds
    refine ⟨_,.legacy oct ne,fun choice => ?_⟩
    change (readDigits Base.octal.radix (removeSeparators (make _ _ _ _).text)).bind
      (fun n => some (Value.number (Number.ofInt n))) = _
    rw [text sub,legacy_mv oct]
    rfl

end Ecma262.Runtime.LiteralAudit
