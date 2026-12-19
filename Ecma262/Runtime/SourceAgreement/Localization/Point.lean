module

public import Ecma262.Runtime.SourceAgreement.Localization.StringLiteral

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals
open Grammar.StringNumeric (Base)

def Hex (d : Nat) := d ∈ Base.hex.codes
def HexRun (ds : List Nat) := ∀ d ∈ ds, Hex d

theorem Hex.notBrace (m : Hex d) : d ≠ 123 ∧ d ≠ 125 := by
  have := digitBounds .hex m;omega

theorem beforeHex (a : HexRun ds) (tail : nextIs HexDigit s = false) : Before Hex ds s := by
  refine ⟨a,?_⟩
  intro d rest eq h
  subst s
  rw [hasHex h] at tail
  contradiction

theorem completeHex (a : HexRun ds) (h : Before Hex bad s) (eq : bad ++ s = ds ++ r) :
    ds.length ≤ bad.length := by
  rcases List.append_eq_append_iff.mp eq with ⟨t,rfl,l⟩|⟨_,rfl,_⟩
  · cases t with
    | nil => simp
    | cons x xs => exact (h.2 _ _ l (a x (by simp))).elim
  · simp

private def pointTree : List Nat → List Node
  | [] => []
  | [d] => [unit .HexDigit d]
  | d :: rest => [make .HexDigits clear rest.reverse (pointTree rest),unit .HexDigit d]

private theorem pointDigits (h : Read c .HexDigits clear ds xs) :
    ds ≠ [] ∧ HexRun ds ∧ xs = pointTree ds.reverse := by
  generalize eq : ds.length = n
  induction n using Nat.strongRecOn generalizing ds xs with
  | ind n ih =>
    obtain ⟨ps,rfl,rest,r,m,enabled,_,d,k⟩ := h
    have body : Body c clear r.rhs (ps.map Fin.val) xs := ⟨ps,rfl,rest,d,k⟩
    change r ∈ rulesHexDigits at m
    simp only [rulesHexDigits,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · obtain ⟨p,ok,same,rfl⟩ := body.last (digitTable .hex c)
      rw [same]
      exact ⟨by simp,by simpa [HexRun,Hex] using ok,rfl⟩
    · obtain ⟨a,_,_,_,same,rfl,prev,t⟩ := body.call (ρ := clear) (by funext p;cases p <;> rfl)
      obtain ⟨p,ok,rfl,rfl⟩ := t.last (digitTable .hex c)
      rw [same] at eq ⊢
      obtain ⟨ne,valid,rfl⟩ := ih a.length (by simp at eq;omega) prev rfl
      refine ⟨by simp,?_,?_⟩
      · intro x m
        rcases List.mem_append.mp m with mem|mem
        · exact valid x mem
        cases List.mem_singleton.mp mem
        exact ok
      · have nr : a.reverse ≠ [] := by simpa using ne
        rw [List.reverse_append,List.reverse_singleton,List.singleton_append,pointTree]
        all_goals simp [nr,Base.digit]
    · have bad := enabled .Sep true (.head _)
      contradiction

def pointNodes (ds : List Nat) := [make .HexDigits clear ds (pointTree ds.reverse)]

private theorem shape (b : Match c [.call .HexDigits [.off .Sep]] ds s xs) :
    ds ≠ [] ∧ HexRun ds ∧ xs = pointNodes ds := by
  obtain ⟨_,rfl,sub⟩ := b.raw.only (ρ := clear) (by funext p;cases p <;> rfl)
  obtain ⟨ne,valid,rfl⟩ := pointDigits sub
  exact ⟨ne,valid,rfl⟩

theorem pointOK (h : Hit c .CodePoint ds s xs) :
    ds ≠ [] ∧ HexRun ds ∧ xs = pointNodes ds ∧ numeralValue 16 ds ≤ 1114111 := by
  obtain ⟨r,m,ck,b⟩ := h.row
  change r ∈ rulesCodePoint at m
  cases List.mem_singleton.mp m
  obtain ⟨ne,valid,rfl⟩ := shape b
  exact ⟨ne,valid,rfl,of_decide_eq_true ck⟩

theorem pointBad (h : Hit c .NotCodePoint ds s xs) :
    ds ≠ [] ∧ HexRun ds ∧ xs = pointNodes ds ∧ 1114111 < numeralValue 16 ds := by
  obtain ⟨r,m,ck,b⟩ := h.row
  change r ∈ rulesNotCodePoint at m
  cases List.mem_singleton.mp m
  obtain ⟨ne,valid,rfl⟩ := shape b
  exact ⟨ne,valid,rfl,of_decide_eq_true ck⟩

theorem fourDigits (h : Hit c .Hex4Digits ds s xs) :
    HexRun ds ∧ ds.length = 4 := by
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesHex4Digits at m
  cases List.mem_singleton.mp m
  obtain ⟨a,ma,_,_,rfl,_,d⟩ := b.glyph (digitTable .hex c)
  obtain ⟨v,mb,_,_,rfl,_,e⟩ := d.glyph (digitTable .hex c)
  obtain ⟨f,mf,_,_,rfl,_,g⟩ := e.glyph (digitTable .hex c)
  obtain ⟨t,mt,rfl,_⟩ := g.raw.last (digitTable .hex c)
  exact ⟨by simp [HexRun,Hex,ma,mb,mf,mt],rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
