module

public import Ecma262.Grammar.TokenAudit.FastString.Widths

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (Reads seq)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {c : Config} {p q : CodePoint} {src rest : Source} {a : Atom} {body : List Atom}

def oct (p : CodePoint) : Bool := OctalDigit.contains [p.val]
def low (p : CodePoint) : Bool := [[48],[49],[50],[51]].contains [p.val]
def high (p : CodePoint) := [p.val] ∈ [[52],[53],[54],[55]]
def nonOctal (p : CodePoint) := [p.val] ∈ [[56],[57]]
def nextOct : Source → Bool
  | [] => false
  | d::_ => oct d

def NextDecimal : Source → Prop
  | [] => False
  | d::_ => [d.val] ∈ DecimalDigit

def EightNine : Source → Prop
  | [] => False
  | d::_ => nonOctal d

theorem digit_classes (h : [p.val] ∈ DecimalDigit) :
    (oct p = true ↔ ¬nonOctal p) ∧ (low p = true ↔ oct p = true ∧ ¬high p) ∧
    (high p → oct p) ∧ (p = 48 → oct p) := by
  have eq : p.val = 48 ↔ p = 48 := ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  rw [←eq]
  simp [oct,OctalDigit,low,high,nonOctal,DecimalDigit] at h ⊢
  omega

theorem oct_digit : lexical c .OctalDigit (p::src) rest ↔ oct p ∧ src = rest := by
  rw [oct,List.contains_iff_mem]
  exact singleton_table rfl rfl

private theorem nonzero : lexical c .NonZeroOctalDigit (p::src) rest ↔
    (oct p ∧ p ≠ 48) ∧ src = rest := by
  have eq : p.val = 48 ↔ p = 48 := ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  constructor
  · intro read
    obtain ⟨r,chunk,m,h,_,sub,ok⟩ := Notation.alternative_iff.mp read
    cases List.mem_singleton.mp (show r ∈ rulesNonZeroOctalDigit from m)
    obtain ⟨digit,rfl⟩ := oct_digit.mp sub
    have part : chunk = input [p] := List.append_cancel_right h.symm
    subst chunk
    exact ⟨⟨digit,by simpa [Condition.holds,input,spelling,eq] using ok⟩,rfl⟩
  · rintro ⟨⟨digit,ne⟩,rfl⟩
    exact Notation.alternative_iff.mpr ⟨_,input [p],.head _,rfl,rfl,oct_digit.mpr ⟨digit,rfl⟩,
      by simp [Condition.holds,input,spelling,eq,ne]⟩

private theorem thenRead {P : Prop} (one : ∀ r, Reads c [a] (p::src) r ↔ P ∧ src = r) :
    Reads c (a::body) (p::src) rest ↔ P ∧ Reads c body src rest := by
  rw [seq]
  constructor
  · rintro ⟨_,read,more⟩
    obtain ⟨ok,rfl⟩ := (one _).mp read
    exact ⟨ok,more⟩
  · exact fun h => ⟨_,(one _).mpr ⟨h.1,rfl⟩,h.2⟩

private theorem look {b : Bool} {opts : List (List Look)} :
    Reads c [.look b opts] src rest ↔ src = rest ∧ opts.any (fun xs => ahead xs (input rest)) = b := by
  constructor
  · rintro ⟨d⟩
    generalize eq : input src = ts at d
    cases d with | look yes next => cases next; exact ⟨Notation.input_inj eq,yes⟩
  · rintro ⟨rfl,yes⟩;exact ⟨.look yes .done⟩

private theorem zero : Reads c [.chars [48]] (p::src) rest ↔ p = 48 ∧ src = rest := by
  exact (TriviaAudit.fixed [48]).trans (iff_of_eq (List.cons.injEq _ _ _ _))

private theorem octLook : Reads c [.look false [[.word OctalDigit]]] src rest ↔
    src = rest ∧ nextOct rest = false := by
  rw [look]
  cases rest <;> simp [nextOct,oct,input,ahead]

theorem nullCase : Reads c numeric (p::src) rest ↔ p = 48 ∧ src = rest ∧ ¬NextDecimal rest := by
  rw [numeric,thenRead (fun _ => zero),look]
  cases rest <;> simp [NextDecimal,input,ahead]

private theorem eight : Reads c [.look true [[.word [[56]]],[.word [[57]]]]] src rest ↔
    src = rest ∧ EightNine rest := by
  rw [look]
  cases rest <;> simp [EightNine,nonOctal,input,ahead]

theorem legacy : lexical c .LegacyOctalEscapeSequence (p::src) rest ↔
    (p = 48 ∧ src = rest ∧ EightNine rest) ∨
    ((oct p ∧ p ≠ 48) ∧ src = rest ∧ nextOct rest = false) ∨
    (low p ∧ lexical c .OctalDigit src rest ∧ nextOct rest = false) ∨
    (high p ∧ lexical c .OctalDigit src rest) ∨
    (low p ∧ ∃ mid, lexical c .OctalDigit src mid ∧ lexical c .OctalDigit mid rest) := by
  have lowCase (t : Source) : lexical c .ZeroToThree (p::src) t ↔ low p ∧ src = t := by
    rw [low,List.contains_iff_mem]; exact singleton_table rfl rfl
  have highCase (t : Source) : lexical c .FourToSeven (p::src) t ↔ high p ∧ src = t :=
    singleton_table rfl rfl
  have rows : lexical c .LegacyOctalEscapeSequence (p::src) rest ↔
      ∃ rule ∈ rulesLegacyOctalEscapeSequence, Reads c rule.rhs (p::src) rest := by
    constructor
    · intro h
      obtain ⟨r,_,m,_,_,sub,_⟩ := Notation.alternative_iff.mp h
      exact ⟨r,m,sub⟩
    · rintro ⟨r,m,sub⟩
      obtain ⟨chunk,eq⟩ := TriviaAudit.suffix sub
      simp only [rulesLegacyOctalEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> apply Notation.alternative_iff.mpr
      all_goals refine ⟨_,input chunk,?_,by rw [eq];exact List.map_append,rfl,sub,rfl⟩
      all_goals repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [rows]
  simp only [rulesLegacyOctalEscapeSequence,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
    exists_or,exists_eq_left]
  rw [thenRead (fun _ => zero),eight,thenRead (fun _ => nonzero),octLook,thenRead lowCase,
    thenRead highCase,thenRead lowCase,seq (.call .OctalDigit []),
    seq (body := [.call .OctalDigit []]) (.call .OctalDigit [])]
  simp only [octLook,and_assoc]
  have cond : (∃ mid, Reads c [.call .OctalDigit []] src mid ∧ mid = rest ∧ nextOct rest = false) ↔
      lexical c .OctalDigit src rest ∧ nextOct rest = false := by
    constructor
    · rintro ⟨_,a,rfl,b⟩; exact ⟨a,b⟩
    · exact fun h => ⟨_,h.1,rfl,h.2⟩
  rw [cond]
  rfl

end Ecma262.Grammar.TokenAudit.FastString
