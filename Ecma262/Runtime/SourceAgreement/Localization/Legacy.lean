module

public import Ecma262.Runtime.SourceAgreement.Localization.Digits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Numerals
open Grammar Lexical
open Grammar.StringNumeric (Base)

def octal (zero : Bool) : NT :=
  if zero then .LegacyOctalIntegerLiteral else .LegacyOctalLikeDecimalDigits
def start (zero : Bool) : List Nat := if zero then [48] else []
def prefixNodes (zero : Bool) : List Node := if zero then [literal [48]] else []

def octalTree (zero : Bool) : List Nat → List Node
  | [] => []
  | [d] => prefixNodes zero ++ [unit .OctalDigit d]
  | d :: xs => [make (octal zero) clear (start zero ++ xs.reverse) (octalTree zero xs),
      unit .OctalDigit d]

def Oct (xs : List Nat) := ∀ d ∈ xs, 48 ≤ d ∧ d ≤ 55
def Dec (xs : List Nat) := ∀ d ∈ xs, 48 ≤ d ∧ d ≤ 57

theorem Oct.dec (h : Oct xs) : Dec xs := by
  intro d m
  have := h d m
  omega

theorem octal_mem (h : d ∈ Base.octal.codes) : 48 ≤ d ∧ d ≤ 55 := by
  simp [Base.codes] at h;omega
theorem decimal_mem (h : d ∈ Base.dec.codes) : 48 ≤ d ∧ d ≤ 57 := by
  simp [Base.codes] at h;omega

private theorem rules (zero : Bool) (c : Config) :
    productions c (octal zero) = [
      ⟨[],(if zero then [.chars [48]] else []) ++ [.call .OctalDigit []],.always⟩,
      ⟨[],[.call (octal zero) [],.call .OctalDigit []],.always⟩] := by cases zero <;> rfl

theorem octalShape (zero : Bool) (h : Read c (octal zero) clear ds xs) :
    ∃ tail, ds = start zero ++ tail ∧ tail ≠ [] ∧ Oct tail ∧ xs = octalTree zero tail.reverse := by
  generalize eq : ds.length = n
  induction n using Nat.strongRecOn generalizing ds xs with
  | ind n ih =>
    obtain ⟨r,m,b⟩ := h.row
    rw [rules] at m
    rcases List.mem_cons.mp m with rfl|k
    · cases zero
      · obtain ⟨d,mem,rfl,rfl⟩ := b.last (digitTable .octal c)
        exact ⟨[d],rfl,by simp,by simpa [Oct] using octal_mem mem,rfl⟩
      · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
        obtain ⟨d,mem,rfl,rfl⟩ := t.last (digitTable .octal c)
        exact ⟨[d],rfl,by simp,by simpa [Oct] using octal_mem mem,rfl⟩
    · cases List.mem_singleton.mp k
      obtain ⟨a,_,_,_,rfl,rfl,prior,t⟩ := b.call (noArgs ..)
      obtain ⟨d,mem,rfl,rfl⟩ := t.last (digitTable .octal c)
      obtain ⟨tail,rfl,nonempty,oct,rfl⟩ := ih a.length (by simp at eq;omega) prior rfl
      refine ⟨tail ++ [d],List.append_assoc ..,by simp,?_,?_⟩
      · intro p inside
        rcases List.mem_append.mp inside with l|r
        · exact oct p l
        cases List.mem_singleton.mp r
        exact octal_mem mem
      · have ne : tail.reverse ≠ [] := by simpa using nonempty
        rw [List.reverse_append,List.reverse_singleton,List.singleton_append,octalTree]
        all_goals simp [ne,Base.digit]

theorem octalUnique (c : Config) (zero : Bool) : Deterministic c (octal zero) clear := by
  intro ds xs ys p q
  obtain ⟨a,rfl,_,_,rfl⟩ := octalShape zero p
  obtain ⟨b,eq,_,_,rfl⟩ := octalShape zero q
  rw [List.append_cancel_left eq]

/-- The first non-octal digit determines where the initial rule ends
and all subsequent left-recursive decimal digits begin. -/
private def legacyPart (c : Config) (a : List Nat) (xs : List Node) :=
  (a = [] ∧ xs = []) ∨ ∃ below, xs = [make .LegacyOctalLikeDecimalDigits clear a below] ∧
    Read c .LegacyOctalLikeDecimalDigits clear a below

private theorem legacyShape (h : legacyPart c a xs) :
    Oct a ∧ xs = if a = [] then [] else
      [make .LegacyOctalLikeDecimalDigits clear a (octalTree false a.reverse)] := by
  rcases h with ⟨rfl,rfl⟩|⟨_,rfl,r⟩
  · simp [Oct]
  obtain ⟨tail,eq,ne,ok,rfl⟩ := octalShape false r
  change a = tail at eq
  subst a
  simp [ne,ok]

private theorem legacyHead (h : Body c clear
    [.opt (.call .LegacyOctalLikeDecimalDigits []),.call .NonOctalDigit []] ds xs) :
    ∃ a d ys, ds = a ++ [d] ∧ xs = ys ++ [unit .NonOctalDigit d] ∧
      legacyPart c a ys ∧ (d = 56 ∨ d = 57) := by
  rcases h.opt with skipped|taken
  · obtain ⟨d,m,rfl,rfl⟩ := skipped.last (nonOctalTable c)
    exact ⟨[],d,[],rfl,rfl,.inl ⟨rfl,rfl⟩,by simpa using m⟩
  · obtain ⟨_,_,_,_,rfl,rfl,p,t⟩ := taken.call (noArgs ..)
    obtain ⟨d,m,rfl,rfl⟩ := t.last (nonOctalTable c)
    exact ⟨_,d,[_],rfl,rfl,.inr ⟨_,rfl,p⟩,by simpa using m⟩


private def later (ds : List Nat) := ds.any (fun n => decide (56 ≤ n))

def nonOctTree : List Nat → List Node
  | [] => []
  | d :: rest =>
    if later rest then [make .NonOctalDecimalIntegerLiteral clear rest.reverse (nonOctTree rest),
      unit .DecimalDigit d]
    else
      let a := rest.reverse.drop 1
      [.terminal (StringNumeric.tokens [48])] ++
        (if a = [] then [] else
          [make .LegacyOctalLikeDecimalDigits clear a (octalTree false a.reverse)]) ++
        [unit .NonOctalDigit d]

structure NonOct (ds : List Nat) (xs : List Node) : Prop where
  leading : ∃ tail, ds = 48 :: tail
  digits : Dec ds
  high : ∃ d ∈ ds, 56 ≤ d
  shape : xs = nonOctTree ds.reverse

theorem NonOct.nonOct (h : NonOct ds xs) : ¬Oct ds := by
  intro ok
  obtain ⟨d,m,h⟩ := h.high
  have := ok d m
  omega

theorem nonOctal (h : Read c .NonOctalDecimalIntegerLiteral clear ds xs) : NonOct ds xs := by
  generalize eq : ds.length = n
  induction n using Nat.strongRecOn generalizing ds xs with
  | ind n ih =>
    obtain ⟨r,m,b⟩ := h.row
    change r ∈ rulesNonOctalDecimalIntegerLiteral at m
    rcases List.mem_cons.mp m with rfl|k
    · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
      obtain ⟨a,d,_,rfl,rfl,p,ok⟩ := legacyHead t
      obtain ⟨oct,rfl⟩ := legacyShape p
      refine ⟨⟨_,rfl⟩,?_,⟨d,by simp,by omega⟩,?_⟩
      · intro x member
        simp at member
        rcases member with rfl|m|rfl
        · decide
        · exact oct.dec x m
        · omega
      · have ne : later (a.reverse ++ [48]) = false := by
          apply List.any_eq_false.mpr
          intro x mem
          simp at mem
          rcases mem with mem|rfl
          · have := oct x mem
            simp;omega
          · decide
        rw [List.reverse_append,List.reverse_append,List.reverse_singleton,List.reverse_singleton,
          List.singleton_append,List.cons_append,nonOctTree]
        simp [ne,literal]
    · cases List.mem_singleton.mp k
      obtain ⟨a,_,_,_,rfl,rfl,p,t⟩ := b.call (noArgs ..)
      obtain ⟨d,mem,rfl,rfl⟩ := t.last (digitTable .dec c)
      have prev := ih a.length (by simp at eq;omega) p rfl
      obtain ⟨e,m,hi⟩ := prev.high
      refine ⟨?_,?_,⟨e,by simp [m],hi⟩,?_⟩
      · obtain ⟨tail,rfl⟩ := prev.leading
        exact ⟨tail ++ [d],rfl⟩
      · intro x inside
        rcases List.mem_append.mp inside with l|r
        · exact prev.digits x l
        cases List.mem_singleton.mp r
        exact decimal_mem mem
      · have yes : later a.reverse = true :=
          List.any_eq_true.mpr ⟨e,List.mem_reverse.mpr m,decide_eq_true hi⟩
        rw [List.reverse_append,List.reverse_singleton,List.singleton_append,nonOctTree]
        simp [yes,prev.shape,Base.digit]

end Ecma262.Runtime.SourceAgreement.Localization.Numerals
