module

public import Ecma262.Grammar.StringNumeric.Digits

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

def Spaces (xs : List Nat) := ∀ d ∈ xs, white d = true

theorem white_range {c : Nat} (h : white c = true) : c < 55296 ∨ (57344 ≤ c ∧ c < 65536) := by
  simp [white] at h
  omega

theorem white_char_sound (ok : Child .StrWhiteSpaceChar node) : Spaces node.text := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  rw [tree_text]
  change _ ∈ rulesStrWhiteSpaceChar at m
  simp only [rulesStrWhiteSpaceChar,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨_,rfl,r,m,_,ns,rfl,h⟩ := h.only no_args
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,tree_text]
    change _ ∈ rulesWhiteSpace at m
    simp only [rulesWhiteSpace,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · rw [h.literal]; simp [Spaces]; rfl
    · rw [h.literal]; simp [Spaces]; rfl
    · rw [h.literal]; simp [Spaces]; rfl
    · rw [h.literal]; simp [Spaces]; rfl
    · obtain ⟨p,rfl,hp⟩ := h.space
      simpa [Spaces,Node.text,Node.span,spell_input] using (white_iff p).mpr (.inr (.inl hp))
  · obtain ⟨_,rfl,r,m,_,ns,rfl,h⟩ := h.only no_args
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,tree_text]
    change _ ∈ rulesLineTerminator at m
    simp only [rulesLineTerminator,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> rw [h.literal] <;> simp [Spaces] <;> rfl

theorem white_char_reads (h : white c = true) : Reads .StrWhiteSpaceChar [c] := by
  have hc : c < 1114112 := by have := white_range h; omega
  have cp : (point c).val = c := Nat.mod_eq_of_lt hc
  have test := (white_iff (point c)).mp (by rwa [cp])
  rw [cp] at test
  have lit := Accepts.chars [c] (by simpa using hc) Accepts.done
  rcases test with sym | classOK | line
  · refine Reads.always (rhs := [.call .WhiteSpace []]) (.head _) (Reads.asArg ?_ no_args)
    refine Reads.always ?_ lit
    simp at sym
    change _ ∈ rulesWhiteSpace
    rcases sym with rfl | rfl | rfl | rfl <;> simp [rulesWhiteSpace]
  · refine Reads.always (rhs := [.call .WhiteSpace []]) (.head _) (Reads.asArg ?_ no_args)
    exact Reads.always (by change _ ∈ rulesWhiteSpace; simp [rulesWhiteSpace])
      (Accepts.charSpace c classOK)
  · refine Reads.always (rhs := [.call .LineTerminator []]) (.tail _ (.head _)) (Reads.asArg ?_ no_args)
    refine Reads.always ?_ lit
    simp at line
    change _ ∈ rulesLineTerminator
    rcases line with rfl | rfl | rfl | rfl <;> simp [rulesLineTerminator]

theorem spaces_sound (node : Node) (ok : Child .StrWhiteSpace node) : Spaces node.text := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  rw [tree_text]
  change _ ∈ rulesStrWhiteSpace at m
  simp only [rulesStrWhiteSpace,List.mem_singleton] at m
  subst r
  obtain ⟨d,tail,rfl,hd,t⟩ := h.call no_args
  have first := white_char_sound hd
  rcases t.opt with skip | take
  · rw [skip.done]
    simpa using first
  · obtain ⟨more,rfl,m⟩ := take.only no_args
    have after := spaces_sound more m
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact fun c hc => (List.mem_append.mp hc).elim (first c) (after c)
termination_by sizeOf node
decreasing_by subst_vars; simp [treeOf]; omega

abbrev blank : Atom := .opt (.call .StrWhiteSpace [])

theorem spaces_reads (whiteText : Spaces xs) (next : Accepts rest ys) :
    Accepts (blank :: rest) (xs ++ ys) := by
  have nonempty (zs : List Nat) (good : Spaces zs) (ne : zs ≠ []) : Reads .StrWhiteSpace zs := by
    induction zs with
    | nil => contradiction
    | cons x xs ih =>
      refine Reads.always (rhs := [.call .StrWhiteSpaceChar [],blank]) (.head _) ?_
      refine (white_char_reads (good x (by simp))).cons no_args ?_
      by_cases empty : xs = []
      · subst xs; exact .skip .done
      · exact .take ((ih (fun c h => good c (by simp [h])) empty).asArg no_args)
  by_cases e : xs = []
  · subst xs; exact .skip next
  · exact .take ((nonempty xs whiteText e).cons no_args next)

theorem take_valid (p : Nat → Bool) (xs : List Nat) :
    ∀ c ∈ xs.takeWhile p, p c = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x
    · simpa [hx] using (show p x = true ∧ ∀ c ∈ xs.takeWhile p, p c = true from ⟨hx,ih⟩)
    · simp [hx]

theorem trim_split (s : JSString) :
    ∃ left right, s.val.map Fin.val = left ++ trim s ++ right ∧ Spaces left ∧ Spaces right := by
  let xs := s.val.map Fin.val
  let ys := (xs.dropWhile white).reverse
  refine ⟨xs.takeWhile white,(ys.takeWhile white).reverse,?_,take_valid white xs,?_⟩
  · have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p:=white) (l:=ys))
    rw [List.reverse_append] at h
    change xs = xs.takeWhile white ++ (ys.dropWhile white).reverse ++ _
    rw [List.append_assoc,h,show ys.reverse = xs.dropWhile white from List.reverse_reverse _]
    exact List.takeWhile_append_dropWhile.symm
  · exact fun c hc => take_valid white ys c (List.mem_reverse.mp hc)

end Ecma262.Grammar.StringNumeric
