module

public import Ecma262.Runtime.SourceAgreement.Localization.Decimal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Numerals
open Grammar Lexical
open Grammar.StringNumeric (Base)

private def integerName : Base → NT
  | .binary => .BinaryIntegerLiteral
  | .octal => .OctalIntegerLiteral
  | .hex => .HexIntegerLiteral
  | .dec => .DecimalIntegerLiteral

private def marker : Base → Nat × Nat
  | .binary => (98,66)
  | .octal => (111,79)
  | .hex => (120,88)
  | .dec => (101,69)

private def radial (b : Base) (d : Nat) := d = (marker b).1 ∨ d = (marker b).2

private theorem selected (x : Base) (notDec : x ≠ .dec) (h : radial x d) :
    ¬numericCode d ∧ d ≠ 110 := by
  cases x <;> simp [radial,marker] at h <;> try contradiction
  all_goals unfold numericCode mantCode decCode Dig;omega

private theorem distinct (h : radial x d) (k : radial y d) : x = y := by
  cases x <;> cases y <;> try rfl
  all_goals simp [radial,marker] at h k;omega

private theorem readRadix (x : Base) (notDec : x ≠ .dec)
    (h : Read c (integerName x) sep ds xs) :
    ∃ d tail sub, ds = 48 :: d :: tail ∧ radial x d ∧
      xs = [literal [48,d],make x.digits sep tail sub] ∧ Digits x tail sub := by
  obtain ⟨r,m,b⟩ := h.row
  have rules : productions c (integerName x) =
      [⟨[],[.chars [48,(marker x).1],.call x.digits [.pass .Sep]],.always⟩,
       ⟨[],[.chars [48,(marker x).2],.call x.digits [.pass .Sep]],.always⟩] := by
    cases x <;> first | rfl | contradiction
  rw [rules] at m
  rcases List.mem_cons.mp m with rfl|last
  · obtain ⟨_,_,rfl,rfl,more⟩ := b.chars
    obtain ⟨_,rfl,q⟩ := more.only (passed c)
    exact ⟨_,_,_,rfl,.inl rfl,rfl,digits x q⟩
  · cases List.mem_singleton.mp last
    obtain ⟨_,_,rfl,rfl,more⟩ := b.chars
    obtain ⟨_,rfl,q⟩ := more.only (passed c)
    exact ⟨_,_,_,rfl,.inr rfl,rfl,digits x q⟩

def Radix (ds : List Nat) (xs : List Node) :=
  ∃ x : Base, x ≠ .dec ∧ ∃ d tail sub, ds = 48 :: d :: tail ∧ radial x d ∧
    xs = [make (integerName x) sep ds [literal [48,d],make x.digits sep tail sub]] ∧
      Digits x tail sub

theorem radixShape (h : Read c .NonDecimalIntegerLiteral sep ds xs) : Radix ds xs := by
  obtain ⟨r,m,b⟩ := h.row
  have which : ∃ x : Base, x ≠ .dec ∧ r.rhs = [.call (integerName x) [.pass .Sep]] := by
    change r ∈ rulesNonDecimalIntegerLiteral at m
    simp only [rulesNonDecimalIntegerLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨.binary,(by intro eq;cases eq),rfl⟩
    · exact ⟨.octal,(by intro eq;cases eq),rfl⟩
    · exact ⟨.hex,(by intro eq;cases eq),rfl⟩
  obtain ⟨x,notDec,row⟩ := which
  rw [row] at b
  obtain ⟨_,rfl,t⟩ := b.only (passed c)
  obtain ⟨_,_,_,rfl,tag,rfl,dig⟩ := readRadix x notDec t
  exact ⟨x,notDec,_,_,_,rfl,tag,rfl,dig⟩

theorem Radix.same (a : Radix ds xs) (b : Radix ds ys) : xs = ys := by
  obtain ⟨x,_,d,l,_,rfl,h,rfl,p⟩ := a
  obtain ⟨y,_,e,r,_,eq,k,rfl,q⟩ := b
  cases eq
  cases distinct h k
  rw [p.shape,q.shape]

theorem Radix.nondecimal (a : Radix ds xs) : ¬decimalWord ds := by
  obtain ⟨x,ne,d,_,_,rfl,h,_⟩ := a
  exact fun k => (selected x ne h).1 (k d (by simp))

theorem Radix.noSuffix (a : Radix ds xs) : 110 ∉ ds := by
  obtain ⟨x,ne,d,_,_,rfl,h,_,p⟩ := a
  intro mem
  simp at mem
  rcases mem with rfl|m
  · exact (selected x ne h).2 rfl
  rcases p.symbols 110 m with code|bad
  · have := digitBounds x code;omega
  · contradiction

end Ecma262.Runtime.SourceAgreement.Localization.Numerals
