module

public import Ecma262.RegExp.Executable.Sets.Enumeration

@[expose] public section

namespace Ecma262.RegExp.Executable
variable {m : Mode} {s t : CharSet m}

namespace Ranges

def castView (eq : s = t) (v : View s) : View t := eq ▸ v

theorem point (a : m.Character) :
    characterRange (.singleton (m := m) a) (.singleton a) = .singleton a := by
  apply CharSet.ext
  rintro (_ | ⟨x,_ | ⟨y,xs⟩⟩)
  · exact Iff.rfl
  · exact (range_contains a a x).trans
      ⟨fun h => Fin.ext (Nat.le_antisymm h.2 h.1),by intro eq; subst x; exact ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  · exact Iff.rfl

def interval (a b : m.Character) :
    View (characterRange (.singleton (m := m) a) (.singleton b)) where
  member
    | [] | _ :: _ :: _ => .isFalse id
    | [x] => decidable_of_iff _ (range_contains a b x).symm
  unique := some (if same : a = b then
      one a (by rw [← same,point])
    else if valid : a.val ≤ b.val then
      notOne (different a b ((range_contains a b a).mpr ⟨Nat.le_refl _,valid⟩)
        ((range_contains a b b).mpr ⟨valid,Nat.le_refl _⟩) same)
    else
      notOne (by
        rintro ⟨c,eq⟩
        have hit := (range_contains a b c).mp (by rw [eq]; rfl)
        exact valid (Nat.le_trans hit.1 hit.2)))

theorem ordinary (skip : ¬(m = .bmp ∧ ¬(s.exactlyOne ∧ t.exactlyOne))) :
    characterRangeOrUnion s t = characterRange s t := by
  apply CharSet.ext
  intro xs
  exact ⟨fun h => h.resolve_right (fun e => skip e.1),Or.inl⟩

theorem no_interval (no : ¬(s.exactlyOne ∧ t.exactlyOne)) :
    characterRange s t = .empty m := by
  apply CharSet.ext
  rintro (_ | ⟨x,_ | ⟨y,xs⟩⟩)
  · exact Iff.rfl
  · refine ⟨?_,False.elim⟩
    rintro ⟨a,b,ha,hb,_⟩
    exact no ⟨⟨_,ha⟩,⟨_,hb⟩⟩
  · exact Iff.rfl

/-- Preserve the exact distinction between the two singleton endpoints
and the Annex B alternative. A missing proof of uniqueness is never
used as proof that a singleton does not exist. -/
inductive Pair (s t : CharSet m) where
  | both (a b : m.Character) (left : s = .singleton a) (right : t = .singleton b)
  | other (no : ¬(s.exactlyOne ∧ t.exactlyOne))

theorem missing (info : Status s) (noneFound : info.val = none) : ¬s.exactlyOne := by
  rintro ⟨x,eq⟩
  have both := (info.property x).mpr eq
  rw [noneFound] at both
  contradiction

def classify (x : View s) (y : View t) : Option (Pair s t) :=
  match status x with
  | none =>
    match status y with
    | none => none
    | some right =>
      match eq : right.val with
      | none => some (.other (fun h => missing right eq h.2))
      | some _ => none
  | some left =>
    match ea : left.val with
    | none => some (.other (fun h => missing left ea h.1))
    | some a =>
      match status y with
      | none => none
      | some right =>
        match eb : right.val with
        | none => some (.other (fun h => missing right eb h.2))
        | some b => some (.both a b ((left.property _).mp ea) ((right.property _).mp eb))

theorem classify_complete (x : View s) (y : View t) (sx : (status x).isSome)
    (sy : (status y).isSome) : (classify x y).isSome := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp sx
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp sy
  simp only [classify,ha,hb]
  split
  · rfl
  · split <;> rfl

def result (annexB : Bool) (s t : CharSet m) :=
  if annexB then characterRangeOrUnion s t else characterRange s t

def choose (annexB : Bool) (x : View s) (y : View t) :
    Pair s t → View (result annexB s t)
  | .both a b left right =>
    castView (by
      have both : s.exactlyOne ∧ t.exactlyOne := ⟨⟨a,left⟩,⟨b,right⟩⟩
      have eq : characterRangeOrUnion s t = characterRange s t :=
        ordinary fun h => h.2 both
      rw [result,eq,ite_self,left,right]) (interval a b)
  | .other no =>
    if legacy : annexB && m == .bmp then
      let dash : m.Character := ⟨45,by cases m <;> decide⟩
      castView (by
        obtain ⟨enabled,bmp⟩ := Bool.and_eq_true_iff.mp legacy
        have mode := beq_iff_eq.mp bmp
        subst m
        simp only [result,enabled,↓reduceIte,legacy_range_fallback s t no]
        rfl) (union x (union y (singleton dash)))
    else
      castView (by
        unfold result
        split
        next enabled =>
          have mode : m ≠ .bmp := fun eq => legacy (by simp [enabled,eq])
          rw [ordinary (fun h => mode h.1),no_interval no]
        · rw [no_interval no]) (empty m)

/-- The compiler checks syntax and ordering. On every successful result,
it has returned precisely the operation selected by the Annex B flag. -/
theorem compile_eq (annexB : Bool) (lo hi : Grammar.Node)
    (ok : compileRange m annexB lo hi s t = some r) : result annexB s t = r := by
  unfold compileRange at ok
  split at ok
  · cases annexB with
    | false => contradiction
    | true =>
      by_cases bmp : m == .bmp
      · simpa [guard,bmp,result] using ok
      · simp [guard,bmp] at ok
        contradiction
  · cases a : classCharacter m lo with
    | none => rw [a] at ok; contradiction
    | some l =>
      cases b : classCharacter m hi with
      | none => simp [a,b] at ok
      | some h =>
        by_cases order : l.val ≤ h.val
        · simpa [a,b,guard,order,result] using ok
        · simp [a,b,guard,order] at ok; contradiction

end Ranges

/-- Return a certified decider for every successful compileRange result.
A failed compilation has no such result. For v-mode inputs of unknown
singleton status, report an unknown view instead of assuming there are
no non-character strings. -/
def range (annexB : Bool) (lo hi : Grammar.Node) (x : View s) (y : View t) :
    Option (∀ r, compileRange m annexB lo hi s t = some r → View r) :=
  (Ranges.classify x y).map fun endpoints =>
    let v := Ranges.choose annexB x y endpoints
    fun _ ok => Ranges.castView (Ranges.compile_eq annexB lo hi ok) v

theorem range_known (annexB : Bool) (lo hi : Grammar.Node) (x : View s) (y : View t)
    (sx : (status x).isSome) (sy : (status y).isSome) :
    (range annexB lo hi x y).isSome := by
  simpa [range] using Ranges.classify_complete x y sx sy

theorem range_total (annexB : Bool) (lo hi : Grammar.Node) (x : View s) (y : View t)
    (ordinary : m ≠ .unicodeSets) :
    (range annexB lo hi x y).isSome :=
  range_known _ _ _ _ _ (status_total x ordinary) (status_total y ordinary)

end Ecma262.RegExp.Executable
