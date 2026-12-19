module

public import Ecma262.Runtime.ParseGlobals
public import Ecma262.Grammar.StringNumeric.DecimalSound

@[expose] public section

namespace Ecma262.Runtime.ParseGlobalsAudit
open Grammar Grammar.StringNumeric NumericText ParseGlobals

/-- Split at the first code unit that fails the predicate, or the end. -/
def Initial (P : α → Prop) (xs front rest : List α) : Prop :=
  xs = front ++ rest ∧ (∀ c ∈ front, P c) ∧ ∀ c tail, rest = c :: tail → ¬ P c

theorem initial_iff {P : α → Prop} {p : α → Bool} (test : ∀ c, P c ↔ p c = true)
    (xs front rest : List α) :
    Initial P xs front rest ↔ front = xs.takeWhile p ∧ rest = xs.dropWhile p := by
  constructor
  · rintro ⟨rfl,valid,stop⟩
    have all : ∀ c ∈ front, p c := fun c h => (test c).mp (valid c h)
    rw [List.takeWhile_append_of_pos all,List.dropWhile_append_of_pos all]
    cases rest with
    | nil => simp
    | cons c tail =>
      have := mt (test c).mpr (stop c tail rfl)
      simp [this]
  rintro ⟨rfl,rfl⟩
  refine ⟨List.takeWhile_append_dropWhile.symm,?_,?_⟩
  · intro c h
    exact (test c).mpr (List.all_eq_true.mp List.all_takeWhile c h)
  · intro c tail eq
    have no := List.head?_dropWhile_not p xs
    rw [eq] at no
    simp at no
    exact mt (test c).mp (by simp [no])

/-- A root observed on an arbitrary list of code points, without a
well-formedness assumption on the String that supplied it. -/
theorem observed {points : Source} (p : Parse {} nt [] (input points)) :
    Child nt (root p) ∧ (root p).text = points.map Fin.val := by
  have first : Observed [.call nt []] p.forest := ⟨_,_,p,rfl⟩
  obtain ⟨child,eq,seen⟩ := first.only no_args
  rw [singleton_forest p] at eq
  have span := p.forest_span
  rw [singleton_forest p] at span
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at span
  refine ⟨by rwa [(List.cons.inj eq).1],?_⟩
  unfold Node.text
  rw [span]
  simp [spell_input]

theorem parse_of_reads {points : Source} (h : Reads nt (points.map Fin.val)) :
    Nonempty (Parse {} nt [] (input points)) := by
  have d := h.asArg no_args []
  have eq : (points.map Fin.val).map point = points := by
    rw [List.map_map]
    exact (List.map_congr_left (fun p _ => Fin.ext (Nat.mod_eq_of_lt p.isLt))).trans (List.map_id _)
  rw [List.append_nil,tokens,eq] at d
  exact d

/-- StrWhiteSpaceChar is the generated union of WhiteSpace and
LineTerminator. Every member is one UTF-16 code unit. -/
def Blank (u : Unit16) : Prop :=
  Nonempty (Parse {} .StrWhiteSpaceChar [] (input [UTF16.single u]))

theorem blank_iff (u : Unit16) : Blank u ↔ white u.val = true := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨h,e⟩ := observed p
    have w := white_char_sound h
    rw [e] at w
    exact w _ (.head _)
  intro h
  exact parse_of_reads (white_char_reads h)

def Trimmed (s : JSString) (us : Units) := ∃ before, Initial Blank s.val before us

theorem trimmed_iff (s : JSString) (us : Units) : Trimmed s us ↔ us = trimStart s := by
  simp [Trimmed,initial_iff (P := Blank) (p := fun u => white u.val) blank_iff,trimStart]

def trimmed (s : JSString) : JSString :=
  ⟨trimStart s,Nat.lt_of_le_of_lt (List.dropWhile_sublist _).length_le s.property⟩

theorem is_trimmed (s : JSString) : Trimmed s (trimmed s).val := (trimmed_iff s _).mpr rfl

end Ecma262.Runtime.ParseGlobalsAudit
