import Ecma262.RegExp.Executable.Sets

namespace Checks.ExecutableSets
open Ecma262 Grammar RegExp RegExp.Executable

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {m : Mode} {s t : CharSet m}

def accepts (view : View s) (xs : List m.Character) := @decide _ (view.member xs)

theorem tested (view : View s) (xs : List m.Character) :
    accepts view xs = true ↔ s.mem xs :=
  @decide_eq_true_iff _ (view.member xs)

theorem exact_operations (x : View s) (y : View t) (xs : List m.Character) :
    (accepts (Executable.union x y) xs = true ↔ s.mem xs ∨ t.mem xs) ∧
    (accepts (Executable.inter x y) xs = true ↔ s.mem xs ∧ t.mem xs) ∧
    (accepts (Executable.subtract x y) xs = true ↔ s.mem xs ∧ ¬t.mem xs) :=
  ⟨tested (Executable.union x y) xs,tested (Executable.inter x y) xs,
   tested (Executable.subtract x y) xs⟩

theorem singleton_known (a : m.Character) :
    (status (Executable.singleton a)).map Subtype.val = some (some a) := rfl

theorem enum_exact (v : View s) (ordinary : m ≠ .unicodeSets) (c : m.Character) :
    (enumerate v (CharSet.onlyCharacters_of_not_sets s ordinary)).val = some c ↔
      s = CharSet.singleton c :=
  (enumerate v (CharSet.onlyCharacters_of_not_sets s ordinary)).property c

theorem interval_membership (a b x : m.Character) :
    accepts (Ranges.interval a b) [x] = true ↔ a.val ≤ x.val ∧ x.val ≤ b.val :=
  (tested _ _).trans (range_contains a b x)

theorem interval_rejects_strings (a b c d : m.Character) (tail : List m.Character) :
    accepts (Ranges.interval a b) [] = false ∧
    accepts (Ranges.interval a b) (c :: d :: tail) = false :=
  ⟨rfl,rfl⟩

/-- The executable view and compileRange agree on the very same result,
regardless of which branch of the specification produced it. -/
theorem total_for_characters (legacy : Bool) (lo hi : Node) (x : View s) (y : View t)
    (ordinary : m ≠ .unicodeSets) (compiled : compileRange m legacy lo hi s t = some result) :
    ∃ mk, Executable.range legacy lo hi x y = some mk ∧
      ∀ xs, accepts (mk result compiled) xs = true ↔ result.mem xs := by
  obtain ⟨mk,eq⟩ := Option.isSome_iff_exists.mp (range_total legacy lo hi x y ordinary)
  exact ⟨mk,eq,fun xs => tested _ xs⟩

def dash : Parse {} .ClassAtom [.off .UnicodeMode] (input [45]) := by
  refine Derivation.call (part := input [45]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .chars (ps := [45]) (ts := []) rfl .done

def literal (a : CodePoint) (allowed : Condition.holds {} [a.val]
    (.exclude [[92],[93],[45]]) = true) :
    Parse {} .ClassAtom [.off .UnicodeMode] (input [a]) := by
  refine Derivation.call (part := input [a]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [a]) (ts := [])
    (r := ⟨[],[.call .SourceCharacter []],.exclude [[92],[93],[45]]⟩)
    (.head _) (by simp) ?_ allowed .done
  exact Derivation.call (part := input [a]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := a) rfl .done) rfl .done

/-- The Annex B non-Unicode ClassAtom for a decimal digit class escape. -/
def digit : Parse {annexB := true} .ClassAtom [.off .UnicodeMode] (input [92,100]) := by
  refine Derivation.call (part := input [92,100]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [92,100]) (ts := [])
    (r := ⟨[],[.chars [92],.call .ClassEscape [.pass .UnicodeMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := [92]) (ts := input [100]) rfl ?_) rfl .done
  refine Derivation.call (part := input [100]) (ts := [])
    (r := ⟨[],[.call .CharacterClassEscape [.pass .UnicodeMode]],.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [100]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [100]) (ts := []) rfl .done) rfl .done

def a := root (literal 97 (by decide))
def z := root (literal 122 (by decide))
def lower := Executable.singleton (m := .bmp) 97
def upper := Executable.singleton (m := .bmp) 122

def digits : View (digitCharacters .bmp) where
  member
    | [x] => inferInstanceAs (Decidable (48 ≤ x.val ∧ x.val ≤ 57))
    | [] | _ :: _ :: _ => .isFalse id

theorem endpoints :
    compileToCharSet .bmp false a = some (.singleton 97) ∧
    compileToCharSet .bmp false z = some (.singleton 122) ∧
    compileToCharSet .bmp false (root digit) true = some (digitCharacters .bmp) ∧
    compileToCharSet .bmp false (root dash) = some (.singleton 45) := ⟨rfl,rfl,rfl,rfl⟩

theorem reversed_rejected (legacy : Bool) :
    compileRange .bmp legacy z a (.singleton 122) (.singleton 97) = none := by
  apply Option.isNone_iff_eq_none.mp
  cases legacy <;> decide +kernel

theorem invalid_class_ranges :
    compileRange .bmp false (root digit) z (digitCharacters .bmp) (.singleton 122) = none ∧
    compileRange .unicode true (root digit) z (digitCharacters .unicode) (.singleton 122) = none ∧
    compileRange .unicodeSets true (root digit) z (digitCharacters .unicodeSets) (.singleton 122) = none :=
  ⟨rfl,rfl,rfl⟩

def testRange (legacy : Bool) (lo hi : Node) (x : View s) (y : View t)
    (inputs : List (List m.Character)) : Option (List Bool) := do
  let mk ← Executable.range legacy lo hi x y
  match eq : compileRange m legacy lo hi s t with
  | none => none
  | some result => return inputs.map (accepts (mk result eq))

theorem ascii_range : testRange false a z lower upper
    [[],[96],[97],[98],[122],[123],[97,98]] = some [false,false,true,true,true,false,false] := by decide +kernel

theorem all_legacy_fallback {t : CharSet .bmp} (lo hi : Node)
    (compiled : compileRange .bmp true lo hi (digitCharacters .bmp) t = some result) :
    result.contains 45 ∧ result.contains 48 ∧ (∀ x, t.contains x → result.contains x) := by
  have no := different (s := digitCharacters .bmp) 48 49 ⟨by decide,by decide⟩
    ⟨by decide,by decide⟩ (by decide)
  have eq := Ranges.compile_eq true lo hi compiled
  change characterRangeOrUnion (digitCharacters .bmp) t = result at eq
  rw [← eq,legacy_range_fallback _ _ (fun both => no both.1)]
  exact ⟨.inr (.inr rfl),.inl ⟨by decide,by decide⟩,fun _ hit => .inr (.inl hit)⟩

#guard testRange true (root digit) z digits upper
  [[44],[45],[47],[48],[49],[57],[58],[97],[122],[123],[]] ==
  some [false,true,false,true,true,true,false,false,true,false,false]

-- Force enumeration even on singleton and empty inputs. The high end
-- of each domain checks inclusive coverage of the last code unit/point.
def uncached (v : View s) : View s := ⟨v.member,none⟩
#guard (status (uncached (Executable.singleton (m := .bmp) 65535))).map Subtype.val == some (some 65535)
#guard (status (uncached (Executable.empty .bmp))).map Subtype.val == some none
#guard (status (uncached (Executable.singleton (m := .unicode) 0x10ffff))).map Subtype.val ==
  some (some 0x10ffff)
#guard (status digits).map Subtype.val == some none

def multi := Executable.union (Executable.string []) (Executable.string [97,98])
def mixed := Executable.union multi (Executable.string [97])

theorem sequences :
    accepts mixed [] = true ∧ accepts mixed [97,98] = true ∧ accepts mixed [97] = true ∧
    accepts mixed [98] = false ∧
    accepts (Executable.subtract mixed (Executable.string [])) [] = false ∧
    accepts (Executable.inter mixed (Executable.string [97])) [97,98] = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem v_mode_uncertainty :
    (status (uncached mixed)).isSome = false ∧
    (status (Executable.string [97,98])).map Subtype.val = some none ∧
    (status (Executable.string [97])).map Subtype.val = some (some 97) ∧
    (status (Executable.inter mixed (Executable.string [97]))).map Subtype.val = some (some 97) :=
  ⟨rfl,rfl,rfl,rfl⟩

def musicStart : Parse {} .ClassSetCharacter [] (input [0x1D11E]) := by
  refine Derivation.call (part := input [0x1D11E]) (ts := [])
    (r := ⟨[],_,.exclude ClassSetSyntaxCharacter⟩)
    (.head _) (by simp) (.look (by decide) ?_) (by decide) .done
  exact Derivation.call (part := input [0x1D11E]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := 0x1D11E) rfl .done) rfl .done

def musicEnd : Parse {} .ClassSetCharacter [] (input [0x1D120]) := by
  refine Derivation.call (part := input [0x1D120]) (ts := [])
    (r := ⟨[],_,.exclude ClassSetSyntaxCharacter⟩)
    (.head _) (by simp) (.look (by decide) ?_) (by decide) .done
  exact Derivation.call (part := input [0x1D120]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := 0x1D120) rfl .done) rfl .done

theorem astral_range :
    testRange false (root musicStart) (root musicEnd)
      (Executable.singleton (m := .unicodeSets) 0x1D11E)
      (Executable.singleton (m := .unicodeSets) 0x1D120)
      [[0x1D11D],[0x1D11E],[0x1D11F],[0x1D120],[0x1D121],[0xD834,0xDD1E]] =
      some [false,true,true,true,false,false] := by decide +kernel

end Checks.ExecutableSets
