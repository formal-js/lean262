import Ecma262.RegExp.Executable.Matcher

namespace Checks.ExecutableMatcher
open Ecma262 Ecma262.RegExp Ecma262.RegExp.Executable

variable {m : Mode} {s : CharSet m}

private def hit (v : View s) (ys : List m.Character) : Bool := @decide _ (v.member ys)

/-- Equality of the two decision procedures for all arguments, including
noncanonical targets and sets with no singleton certificate. -/
theorem inverse_agrees (v : View s) (ys : List m.Character) :
    hit (canonicalImage v) ys = hit (image (canonicalize m true) v) ys := by
  apply Bool.eq_iff_iff.mpr
  simp [hit]

theorem arbitrary_map_in_order :
    hit (image (m := .unicodeSets) (fun x => x + 1) (string [0,1])) [1,2] = true := by rfl

theorem empty_preimage :
    hit (image (m := .unicodeSets) (fun _ => 42) (string [])) [] = true := by rfl

theorem length_preserved (f : CodePoint → CodePoint) :
    hit (image (m := .unicodeSets) f (string [97])) [97,98] = false := by rfl

private def legacy (invert : Bool) : Matcher .bmp .forward :=
  (matcher {} .forward (singleton 97) invert (by simp)).val

theorem inverted_miss :
    compilePattern {} (legacy true) [97] 0 (by decide) = none := by rfl

theorem inverted_hit :
    compilePattern {capturingGroupsCount := 2} (legacy true) [98] 0 (by decide) =
      some (.ok ⟨1,by decide,[none,none]⟩) := by rfl

theorem inverted_end :
    compilePattern {} (legacy true) [] 0 (by decide) = none := by rfl

private def choicesView :=
  union (string [97]) (union (string [97,98]) (string []))

private def alternatives (d : Direction) : Matcher .unicodeSets d :=
  (matcher {} d choicesView false (by simp)).val

theorem longest :
    compilePattern {} (alternatives .forward) [97,98,99] 0 (by decide) =
      some (.ok ⟨2,by decide,[]⟩) := by rfl

theorem backward_source_order :
    runMatcher (alternatives .backward) [99,97,98] ⟨3,by decide,[]⟩ =
      some (.ok ⟨1,by decide,[]⟩) := by rfl

theorem retry_shorter :
    alternatives .forward [97,98] ⟨0,by decide,[]⟩ (fun y _ =>
      if y.index = 2 then none else some (.ok y)) =
      some (.ok ⟨1,by decide,[]⟩) := by rfl

theorem retry_empty :
    alternatives .forward [97,98] ⟨0,by decide,[]⟩ (fun y _ =>
      if y.index > 0 then none else some (.ok y)) =
      some (.ok ⟨0,by decide,[]⟩) := by rfl

theorem propagate_error :
    alternatives .forward [97,98] ⟨0,by decide,[]⟩ (fun y _ =>
      if y.index = 2 then some (.error .captureIndex) else some (.ok y)) =
      some (.error .captureIndex) := by rfl

theorem empty_at_end :
    compilePattern {} (alternatives .forward) [97] 1 (by decide) =
      some (.ok ⟨1,by decide,[]⟩) := by rfl

theorem unicode_singleton :
    compilePattern {} (matcher {ignoreCase := true} .forward
      (singleton (m := .unicodeSets) 0x212a) false (by simp)).val [107,98,99] 0 (by decide) =
      some (.ok ⟨1,by decide,[]⟩) := by rfl

private def uncached (v : View s) : View s := { v with unique := none }

theorem only_characters_unknown :
    runMatcher (matcher {} .backward
      (uncached (singleton (m := .unicodeSets) 97)) false (by simp)).val
      [99,97] ⟨2,by decide,[]⟩ = some (.ok ⟨1,by decide,[]⟩) := by rfl

private theorem hit_true (v : View s) (ys : List m.Character) (h : s.mem ys) :
    hit v ys = true := @decide_eq_true _ (v.member ys) h

private theorem hit_false (v : View s) (ys : List m.Character) (h : ¬s.mem ys) :
    hit v ys = false := @decide_eq_false _ (v.member ys) h

theorem casefold_sequence :
    hit (canonicalImage (string [0x212a,0x17f])) [107,115] = true := by
  apply hit_true
  exact ⟨[0x212a,0x17f],rfl,rfl⟩

theorem casefold_source_order :
    hit (canonicalImage (string [0x212a,0x17f])) [115,107] = false := by
  apply hit_false
  rintro ⟨xs,h,eq⟩
  change xs = [0x212a,0x17f] at h
  subst xs
  exact (by decide : ([0x212a,0x17f] : List CodePoint).map (canonicalize .unicodeSets true)
    ≠ [115,107]) eq

/- Exercise the compiled inverse with nontrivial, multi-valued fibers.
These runtime checks supplement the proofs above. -/
#guard hit (canonicalImage (uncached (singleton (m := .unicode) 0x212a))) [107] &&
  !hit (canonicalImage (uncached (singleton (m := .bmp) 0x212a))) [75] &&
  hit (canonicalImage (uncached (singleton (m := .bmp) 97))) [65] &&
  !hit (canonicalImage (uncached (singleton (m := .unicode) 107))) [75] &&
  hit (canonicalImage (string [0x212a,0x17f])) [107,115] &&
  !hit (canonicalImage (string [0x212a,0x17f])) [115,107] &&
  hit (canonicalImage (string [0x10400,0xd800])) [0x10428,0xd800] &&
  !hit (image (m := .unicode) (fun _ => 15) (uncached (singleton 97))) [16]

end Checks.ExecutableMatcher
