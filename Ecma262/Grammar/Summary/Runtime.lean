module

public import Ecma262.Grammar.Summary.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Summary

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- These three Annex A sections have no syntactic dependencies on
Script or Module. Follow each one through the lexical rules it uses. -/
inductive RuntimePart where
  | numbers | offsets | patterns

namespace RuntimePart

def part : RuntimePart → Part
  | .numbers => .numbers
  | .offsets => .offsets
  | .patterns => .patterns

def imported : RuntimePart → List NT
  | .numbers => [.WhiteSpace,.LineTerminator,.SignedInteger,.NonDecimalIntegerLiteral,
      .DecimalDigits,.ExponentPart,.DecimalDigit,.ExponentIndicator,.NumericLiteralSeparator,
      .BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,.BinaryDigits,.OctalDigits,
      .HexDigits,.BinaryDigit,.OctalDigit,.HexDigit]
  | .offsets => [.DecimalDigit]
  | .patterns => [.SourceCharacter,.AsciiLetter,.CodePoint,.DecimalDigit,.DecimalDigits,
      .Hex4Digits,.HexDigit,.HexDigits,.HexEscapeSequence,.IdentifierPartChar,.IdentifierStartChar,
      .NonZeroDigit,.NumericLiteralSeparator,.UnicodeIDContinue,.UnicodeIDStart]

def library (p : RuntimePart) := entries p.part ++ p.imported

theorem imports (p : RuntimePart) {n : NT} (h : n ∈ p.imported) :
    n ∈ entries .lexical ∧ ∀ c, productions c n = rows n := by
  have cert : p.imported.all (fun m =>
      (entries .lexical).contains m && (change m).scope == .ordinary) = true := by
    cases p <;> decide +kernel
  obtain ⟨mem,ordinary⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ h)
  refine ⟨List.contains_iff_mem.mp mem,fun c => (same c n).mpr ?_⟩
  rw [eq_of_beq ordinary]
  rfl

theorem closed (p : RuntimePart) (n : NT) (mem : p.library.contains n = true) :
    (rows n).all (fun r => r.rhs.all (uses p.library.contains)) = true := by
  have cert : p.library.all (fun m =>
      (rows m).all (fun r => r.rhs.all (uses p.library.contains))) = true := by
    cases p <;> decide +kernel
  exact List.all_eq_true.mp cert _ (List.contains_iff_mem.mp mem)

private theorem stable (p : RuntimePart) {c : Config}
    (active : p = .patterns → c.annexB = false ∨ c.unicodePattern = true)
    (n : NT) (mem : p.library.contains n = true) : productions c n = rows n := by
  rcases List.mem_append.mp (List.contains_iff_mem.mp mem) with here|there
  · have cert : (entries p.part).all (fun m =>
        (change m).scope == .ordinary ||
          ((p.part == .patterns) && (change m).scope == .patterns)) = true := by
      cases p <;> decide +kernel
    apply (same c n).mpr
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cert _ here) with ordinary|changed
    · rw [eq_of_beq ordinary]
      rfl
    · cases p <;> try contradiction
      change (change n).scope == .patterns at changed
      rw [eq_of_beq changed]
      rcases active rfl with h|h <;> simp [Scope.active,h]
  · exact (imports p there).2 c

/-- Number and offset grammar derivations coincide in every host mode.
For the regular expression section this includes Unicode and Unicode
Sets patterns, even on hosts which support the Annex B BMP grammar. -/
theorem forests (p : RuntimePart) {c : Config} {n : NT} {args : List Argument} {ts : Stream}
    (member : n ∈ entries p.part)
    (active : p = .patterns → c.annexB = false ∨ c.unicodePattern = true)
    (xs : List Node) :
    (∃ d : Parse c n args ts, d.forest = xs) ↔ (∃ d : Goal c n args ts, d.forest = xs) := by
  have here : p.library.contains n = true :=
    List.contains_iff_mem.mpr (List.mem_append_left _ member)
  exact Summary.forests (body := [.call n args]) p.library.contains p.closed (p.stable active)
    (Bool.and_eq_true_iff.mpr ⟨here,rfl⟩) xs

end RuntimePart
end Ecma262.Grammar.Summary
