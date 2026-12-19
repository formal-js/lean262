module

public import Ecma262.RegExp.Reader.Escape.ClassRewrite

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

open UnicodeRewrite.Tail

variable {slots : Slots} {src out : JSString}

private theorem point_width (u : Unit16) :
    ((special u).getD [u]).length ≤ ((hexadecimal u).getD [u]).length := by
  unfold Respell.special hexadecimal
  split <;> split <;> first
    | exact (show 1 ≤ 4 by decide)
    | exact (show 2 ≤ 4 by decide)
    | exact (show 1 ≤ 6 by decide)
    | exact (show 2 ≤ 6 by decide)
    | exact Nat.le_refl _
    | grind

private theorem escaped_width (u v : Unit16) :
    ((special v).getD [u,v]).length ≤ ((hexadecimal v).getD [u,v]).length := by
  unfold Respell.special hexadecimal
  split <;> split <;> first
    | exact (show 1 ≤ 4 by decide)
    | exact (show 2 ≤ 4 by decide)
    | exact (show 1 ≤ 6 by decide)
    | exact (show 2 ≤ 6 by decide)
    | exact Nat.le_refl _
    | grind

/-- Pointwise hexadecimal spelling never rescues an overlong first
proposal, even when slashes occur inside character classes. -/
theorem uniform_width (inside : Bool) (text : Units) :
    (propose inside text).length ≤ (uniform text).length := by
  induction inside,text using propose.induct with
  | case1 => exact Nat.le_refl _
  | case2 _ u => exact point_width u
  | case3 inside u v rest esc ih =>
    rw [propose,uniform,ite_eq_left esc,ite_eq_left esc,List.length_append,List.length_append]
    exact Nat.add_le_add (escaped_width u v) ih
  | case4 inside u v rest no next ih =>
    rw [propose,uniform,ite_eq_right no,ite_eq_right no,List.length_append,List.length_append]
    refine Nat.add_le_add ?_ ih
    split
    · rename_i h
      have slash : u.val = 47 := eq_of_beq (Bool.and_eq_true_iff.mp h).2
      rw [show u = 47 from Fin.ext slash];decide
    exact point_width u

def Shortens (slots : Slots) :=
  (∃ s ∈ compressed slots.source, CanDisplay slots s) ∨
  (∃ runs s, Segments.table slots.annexB slots.pattern = some runs ∧
      Segments.compact runs = some s ∧ Segments.Checks slots runs s) ∨
  (∃ s, Periodic.propose slots none = some s ∧ Periodic.Certified slots s)

theorem fits_pointwise (uni : Unicode slots.flags)
    (ok : Ready slots) (member : out ∈ pointwise slots.source)
    (pass : CanDisplay slots out) :
    (propose false slots.source.val).length < 2^53 := by
  by_cases nil : slots.source.val = []
  · rw [nil];decide
  have pos : slots.source.val.isEmpty = false := by simp [nil]
  rw [pointwise,pos,ite_eq_right (by decide)] at member
  rcases List.mem_cons.mp member with rfl|other
  · have closed := UnicodeDisplay.main_closed (main_of_unicode uni) ok.parsed
    have same := Tail.suffix ((body_iff closed (nonempty nil true)).mp (necessary pass.1))
    change propose false slots.source.val = slots.source.val at same
    rw [same];exact slots.source.property
  obtain ⟨xs,mem,h⟩ := List.mem_filterMap.mp other
  have size : xs.length < 2^53 := by
    rw [fromUnits] at h; split at h <;> first | assumption | contradiction
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact size
  exact Nat.lt_of_le_of_lt (uniform_width false _) size


/-- On the complete Unicode domain, size of the first proposal and
three optional compression certificates give the exact success test.
This characterizes this reader, not all legal implementation choices. -/
theorem domain (uni : Unicode slots.flags) (budget : Nat) :
    (display slots budget).isSome = true ↔
      validFlags slots.flags = true ∧ Escape.parses slots slots.source slots.pattern ∧
        ((propose false slots.source.val).length < 2^53 ∨ Shortens slots) := by
  constructor
  · intro ok
    have valid := Ready.necessary (Option.get _ ok).property
    refine ⟨valid.flags,valid.parsed,?_⟩
    rw [display] at ok
    split at ok
    · rename_i proof h
      have hit := (displayOrCompact_iff slots budget none).mp (by rw [h];rfl)
      rcases hit.2 with ⟨s,member,pass⟩|other
      · rw [candidates,List.mem_append] at member
        exact member.elim (fun pos => .inl (fits_pointwise uni valid pos pass))
          (fun pos => .inr (.inl ⟨_,pos,pass⟩))
      · exact .inr (.inr (.inl other))
    · obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp ok
      exact .inr (.inr (.inr ⟨out.val,(Periodic.fallback_iff ..).mp (by rw [h];rfl)⟩))
  · rintro ⟨flags,parsed,result⟩
    have ready := Leaf.initialized uni flags parsed
    have old (hit : (displayOrCompact slots budget).isSome = true) :
        (display slots budget).isSome = true := by rw [display_preserves hit,hit]
    rcases result with fits|⟨s,pos,pass⟩|short|⟨s,h⟩
    · have chosen := (complete uni ready fits budget budget).2.1
      cases a : display slots budget <;> simp [a] at chosen ⊢
    · exact old ((displayOrCompact_iff ..).mpr ⟨ready,.inl ⟨s,
        List.mem_append_right _ pos,pass⟩⟩)
    · exact old ((displayOrCompact_iff ..).mpr ⟨ready,.inr short⟩)
    · have rescue := (Periodic.fallback_iff budget none).mpr h
      rw [display];split
      · rfl
      cases eq : Periodic.fallback slots budget none <;> simp [eq] at rescue ⊢

theorem size_iff (u : Unicode slots.flags) (ok : Ready slots)
    (nonuniform : Nonuniform slots.source.val)
    (noRuns : Segments.table slots.annexB slots.pattern = none)
    (noBlock : Periodic.plain slots.annexB slots.pattern = none) (budget : Nat) :
    (display slots budget).isSome = true ↔
      (propose false slots.source.val).length < 2^53 := by
  rw [domain u budget,and_iff_right ok.flags,and_iff_right ok.parsed]
  refine or_iff_left ?_
  rintro (⟨s,pos,_⟩|⟨_,_,read,_⟩|⟨_,_,_,_,_,read,_⟩)
  · rw [no_run nonuniform] at pos;contradiction
  · rw [noRuns] at read;contradiction
  · rw [noBlock] at read;contradiction
end Ecma262.RegExp.Reader.ClassRewrite
