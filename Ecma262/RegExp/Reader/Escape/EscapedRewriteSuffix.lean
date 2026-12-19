module

public import Ecma262.RegExp.Reader.Escape.NestedRewrite

@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def trigger (p : CodePoint) : Prop := p.val ∈ [47,10,13,8232,8233]

theorem triggered {p} (h : trigger p) : p = 47 ∨ p = 10 ∨ p = 13 ∨ p = 8232 ∨ p = 8233 := by
  simp only [trigger,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (.inl (Fin.ext h))))
  exact .inr (.inr (.inr (.inr (Fin.ext h))))

/-- Retain the exact first changed delimiter and the common prefix.
There may be arbitrarily many further differences after this point. -/
inductive Delta : Grammar.Stream → Grammar.Stream → Prop
  | same (ts) : Delta ts ts
  | change (pre : Grammar.Stream) {p} (h : trigger p) (a b : Grammar.Stream) :
      Delta (pre ++ (input [p] ++ a)) (pre ++ (input (chunk p) ++ b))

variable {ts us xs ys pre rest : Grammar.Stream} {p : CodePoint}

theorem Delta.left (d : Delta ts us) (xs : Grammar.Stream) : Delta (xs ++ ts) (xs ++ us) := by
  cases d with
  | same => exact .same _
  | @change pre cp h a b =>
    simpa only [List.append_assoc] using change (xs ++ pre) h a b

theorem Delta.point (d : Delta ts us) (p : CodePoint) :
    Delta (input [p] ++ ts) (input (chunk p) ++ us) := by
  by_cases h : trigger p
  · exact .change [] h _ _
  rw [chunk_same p h];exact d.left _

/-- When the new suffix begins partway through a would-be earlier
Unicode escape, that competitor cannot consume the inserted text. -/
def Opaque (xs : Grammar.Stream) : Prop :=
  ∀ {p}, trigger p → ∀ (pre rest tail : Grammar.Stream),
    xs ++ rest = pre ++ (input (chunk p) ++ tail) → xs.length ≤ pre.length

theorem plain (ok : 92 ∉ spelling xs) : Opaque xs := by
  intro p h pre rest tail eq
  rcases List.append_eq_append_iff.mp eq with ⟨_,rfl,_⟩|⟨more,rfl,start⟩
  · simp
  cases more with
  | nil => simp
  | cons t more =>
    have head : t = ⟨[92],false,[]⟩ := by
      rcases triggered h with rfl|rfl|rfl|rfl|rfl <;> exact (List.cons.inj start).1.symm
    subst t
    exact (ok (by simp [spelling];exact .inr (.inl rfl))).elim

theorem Opaque.join (x : Opaque xs) (y : Opaque ys) : Opaque (xs ++ ys) := by
  intro p h pre rest tail eq
  rw [List.append_assoc] at eq
  have le := x h pre _ _ eq
  obtain ⟨s,rfl,next⟩ : ∃ s, pre = xs ++ s ∧ ys ++ rest = s ++ (input (chunk p) ++ tail) := by
    rcases List.append_eq_append_iff.mp eq with got|⟨s,rfl,other⟩
    · exact got
    have empty : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at le;omega)
    subst s
    exact ⟨[],by simp,by simpa using other.symm⟩
  simpa only [List.length_append,Nat.add_le_add_iff_left] using y h s _ _ next

theorem Delta.original (d : Delta ts us) (x : Opaque xs) (part : xs ++ rest = us) :
    ∃ tail, ts = xs ++ tail := by
  cases d with
  | same => exact ⟨_,part.symm⟩
  | @change pre cp h a b =>
    have le := x h pre rest b part
    rcases List.append_eq_append_iff.mp part with ⟨s,rfl,_⟩|⟨s,rfl,_⟩
    · exact ⟨_,List.append_assoc ..⟩
    have empty : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at le;omega)
    subst s
    exact ⟨input [cp] ++ a,by simp⟩

/-- Restrict changed lookaheads to the actual words that can occur
within a Pattern. None inspect a slash, backslash or line terminator. -/
def safeLook : Look → Bool
  | .word words => words.all fun text => ![[92],[47],[10],[13],[8232],[8233]].contains text
  | .noLT => false

theorem Delta.ahead {as : List Look} (ok : as.all safeLook = true) (d : Delta ts us) :
    Grammar.ahead as ts = Grammar.ahead as us := by
  induction as generalizing ts us with
  | nil => rfl
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases a with
    | noLT => have fail := ok.1; contradiction
    | word choices =>
      cases d with
      | same => rfl
      | @change pre cp h a b =>
        cases pre with
        | cons t ts =>
          simp only [List.cons_append,Grammar.ahead,ih ok.2 (Delta.change ts h a b)]
        | nil =>
          have no (n : Nat) (mem : [n] ∈ [[92],[47],[10],[13],[8232],[8233]]) :
              choices.contains [n] = false := by
            apply Bool.eq_false_iff.mpr
            intro yes
            have bad := List.all_eq_true.mp (show choices.all _ = true from ok.1) _
              (List.contains_iff_mem.mp yes)
            simp [mem] at bad
          have orig : choices.contains [cp.val] = false := no _ (by simp [trigger] at h ⊢;grind)
          have changed := no 92 (.head _)
          have first : ∃ ts, input (chunk cp) ++ b = ⟨[92],false,[]⟩ :: ts := by
            rcases triggered h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
          obtain ⟨ts,eq⟩ := first
          rw [eq]
          change (choices.contains [cp.val] && Grammar.ahead as a) =
            (choices.contains [92] && Grammar.ahead as ts)
          rw [orig,changed];rfl

end Ecma262.RegExp.Reader.EscapedRewrite
