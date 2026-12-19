module

public import Ecma262.RegExp.Executable.Base

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Executable
variable {m : Mode} {s t : CharSet m}

/-- The inner none certifies non-singleton status. The outer none
in View.unique means that the status has not been computed. -/
abbrev Status (s : CharSet m) :=
  {v : Option m.Character // ∀ x, v = some x ↔ s = .singleton x}

def one {s : CharSet m} (x : m.Character) (eq : s = .singleton x) : Status s :=
  ⟨some x,fun y => ⟨fun hit => by cases hit; exact eq,
    fun h => congrArg some (singleton_injective _ _ (eq.symm.trans h))⟩⟩

def notOne (no : ¬s.exactlyOne) : Status s :=
  ⟨none,fun x => ⟨(fun h => nomatch h),fun h => (no ⟨x,h⟩).elim⟩⟩

theorem empty_not_one (m : Mode) : ¬(CharSet.empty m).exactlyOne := by
  rintro ⟨x,eq⟩
  have belongs : (CharSet.singleton (m := m) x).contains x := rfl
  rw [← eq] at belongs
  exact belongs

def empty (m : Mode) : View (.empty m) where
  member _ := .isFalse id
  unique := some (notOne (empty_not_one m))

def singleton (x : m.Character) : View (.singleton (m := m) x) where
  member
    | [y] => decEq y x
    | [] | _ :: _ :: _ => .isFalse id
  unique := some (one x rfl)

theorem string_not_one (xs : List CodePoint) (len : xs.length ≠ 1) :
    ¬(CharSet.string xs).exactlyOne := by
  rintro ⟨x,eq⟩
  have belongs : (CharSet.string xs).mem xs := rfl
  rw [eq] at belongs
  exact len (CharSet.characters_only (m := .unicodeSets) (· = x) xs belongs)

def string (xs : List CodePoint) : View (.string xs) where
  member ys := decEq ys xs
  unique := some (match xs with
    | [x] => one x (CharSet.string_singleton x)
    | [] => notOne (string_not_one [] (by decide))
    | a :: b :: tail => notOne (string_not_one (a :: b :: tail) (by simp)))

theorem different (x y : m.Character) (hx : s.contains x) (hy : s.contains y) (ne : x ≠ y) :
    ¬s.exactlyOne := by
  rintro ⟨z,eq⟩
  rw [eq,CharSet.contains_singleton] at hx hy
  exact ne (hx.trans hy.symm)

theorem singleton_mem (x : m.Character) (xs : List m.Character) :
    (CharSet.singleton (m := m) x).mem xs ↔ xs = [x] := by
  cases xs with
  | nil => simp [CharSet.singleton,CharSet.characters]
  | cons y rest => cases rest <;> simp [CharSet.singleton,CharSet.characters]

/-- Extract an endpoint with its equality proof when one is already
known. No assumptions about other members are made on an unknown view. -/
def endpoint (v : View s) : Option {a : m.Character // s = .singleton a} := do
  let status ← v.unique
  match eq : status.val with
  | none => none
  | some x => return ⟨x,(status.property x).mp eq⟩

def unionStatus (x : View s) (y : View t) : Option (Status (s.union t)) := do
  let ⟨a,sa⟩ ← endpoint x
  let ⟨b,tb⟩ ← endpoint y
  if same : a = b then
    return one a (by
      rw [sa,tb,← same]
      exact CharSet.ext fun _ => or_self_iff)
  else
    have left : s.contains a := by rw [sa]; rfl
    have right : t.contains b := by rw [tb]; rfl
    return notOne (different a b (.inl left) (.inr right) same)

def union (x : View s) (y : View t) : View (s.union t) where
  member xs :=
    match x.member xs with
    | .isTrue left => .isTrue (.inl left)
    | .isFalse no =>
      match y.member xs with
      | .isTrue right => .isTrue (.inr right)
      | .isFalse no' => .isFalse fun h => no' (h.resolve_left no)
  unique := unionStatus x y

private def bounded (v : View s) (x : m.Character)
    (bound : ∀ xs, s.mem xs → xs = [x]) : Status s :=
  match v.member [x] with
  | .isTrue hit => one x (by
      apply CharSet.ext
      intro xs
      rw [singleton_mem]
      exact ⟨bound xs,fun eq => eq.symm ▸ hit⟩)
  | .isFalse no =>
    notOne (by
      rintro ⟨y,eq⟩
      have mem : s.mem [y] := by rw [eq]; rfl
      exact no ((bound _ mem) ▸ mem))

private def withBound (v : View s) (b : View t)
    (subset : ∀ xs, s.mem xs → t.mem xs) : Option (Status s) := do
  let ⟨x,eq⟩ ← endpoint b
  return bounded v x fun xs mem => (singleton_mem x xs).mp (eq ▸ subset xs mem)

def inter (x : View s) (y : View t) : View (s.inter t) :=
  let v : View (s.inter t) := ⟨fun xs =>
    match x.member xs with
    | .isFalse no => .isFalse fun h => no h.1
    | .isTrue yes =>
      match y.member xs with
      | .isTrue yes' => .isTrue ⟨yes,yes'⟩
      | .isFalse no => .isFalse fun h => no h.2,none⟩
  {v with unique := withBound v x (fun _ h => h.1) <|> withBound v y (fun _ h => h.2)}

def subtract (x : View s) (y : View t) : View (s.subtract t) :=
  let v : View (s.subtract t) := ⟨fun xs =>
    match x.member xs with
    | .isFalse no => .isFalse fun h => no h.1
    | .isTrue yes =>
      match y.member xs with
      | .isTrue yes' => .isFalse fun h => h.2 yes'
      | .isFalse no => .isTrue ⟨yes,no⟩,none⟩
  {v with unique := withBound v x (fun _ h => h.1)}

end Ecma262.RegExp.Executable
