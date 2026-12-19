module

public import Ecma262.Text

@[expose] public section

namespace Ecma262.RegExp

/-- The two unicode flags cannot both be set on a valid RegExp. -/
inductive Mode where
  | bmp | unicode | unicodeSets
  deriving DecidableEq, Repr

def hasEitherUnicodeFlag : Mode → Bool
  | .bmp => false
  | .unicode | .unicodeSets => true

abbrev Mode.Character (m : Mode) := Fin (if m == .bmp then 65536 else 1114112)

/-- A singleton list and the corresponding character are one and the
same set element. Only v-mode sets can contain other lengths. -/
structure CharSet (m : Mode) where
  mem : List m.Character → Prop
  admissible : ∀ s, mem s → m = .unicodeSets ∨ s.length = 1

namespace CharSet
variable {m : Mode}

instance : Membership (List m.Character) (CharSet m) := ⟨CharSet.mem⟩

def contains (s : CharSet m) (c : m.Character) : Prop := s.mem [c]

@[ext] theorem ext {s t : CharSet m} (h : ∀ xs, s.mem xs ↔ t.mem xs) : s = t := by
  cases s
  cases t
  congr 1
  exact funext (fun xs => propext (h xs))

def empty (m : Mode) : CharSet m := ⟨fun _ => False, fun _ h => False.elim h⟩

def characters (p : m.Character → Prop) : CharSet m :=
  ⟨fun xs => match xs with | [c] => p c | _ => False, by
    rintro (_ | ⟨c, _ | ⟨d,tail⟩⟩) h
    · contradiction
    · exact .inr rfl
    · contradiction⟩

def singleton (c : m.Character) : CharSet m := characters (· = c)

def strings (p : List CodePoint → Prop) : CharSet .unicodeSets :=
  ⟨p,fun _ _ => .inl rfl⟩

def string (xs : List CodePoint) : CharSet .unicodeSets := strings (· = xs)

def union (s t : CharSet m) : CharSet m :=
  ⟨fun xs => s.mem xs ∨ t.mem xs,fun xs h => h.elim (s.admissible xs) (t.admissible xs)⟩

def inter (s t : CharSet m) : CharSet m :=
  ⟨fun xs => s.mem xs ∧ t.mem xs,fun xs h => s.admissible xs h.1⟩

def subtract (s t : CharSet m) : CharSet m :=
  ⟨fun xs => s.mem xs ∧ ¬t.mem xs,fun xs h => s.admissible xs h.1⟩

instance : Union (CharSet m) := ⟨union⟩
instance : Inter (CharSet m) := ⟨inter⟩
instance : SDiff (CharSet m) := ⟨subtract⟩
instance : EmptyCollection (CharSet m) := ⟨empty m⟩

def onlyCharacters (s : CharSet m) : Prop := ∀ xs, s.mem xs → xs.length = 1

def image (f : m.Character → m.Character) (s : CharSet m) : CharSet m :=
  ⟨fun ys => ∃ xs, s.mem xs ∧ xs.map f = ys, by
    rintro _ ⟨xs,h,rfl⟩
    simpa using s.admissible xs h⟩

@[simp] theorem contains_characters (p : m.Character → Prop) (c : m.Character) :
    (characters p).contains c ↔ p c := Iff.rfl

@[simp] theorem contains_singleton (c d : m.Character) : (singleton c).contains d ↔ d = c :=
  Iff.rfl

theorem string_singleton (c : CodePoint) :
    string [c] = singleton (m := .unicodeSets) c := by
  apply ext
  rintro (_ | ⟨d,_ | ⟨e,tail⟩⟩)
  · change ([] : List CodePoint) = [c] ↔ False
    simp
  · exact ⟨fun h => (List.cons.inj h).1,fun h => congrArg (fun p : CodePoint => [p]) h⟩
  · change (d :: e :: tail : List CodePoint) = [c] ↔ False
    exact ⟨fun h => (by cases (List.cons.inj h).2),False.elim⟩

theorem onlyCharacters_of_not_sets (s : CharSet m) (hm : m ≠ .unicodeSets) :
    s.onlyCharacters := fun xs h => (s.admissible xs h).resolve_left hm

theorem characters_only (p : m.Character → Prop) : (characters p).onlyCharacters := by
  rintro (_ | ⟨c,_ | ⟨d,tail⟩⟩) h <;> simp_all [characters]

theorem contains_image (f : m.Character → m.Character) (s : CharSet m) (c : m.Character) :
    (s.image f).contains c ↔ ∃ a, s.contains a ∧ f a = c := by
  constructor
  · rintro ⟨(_ | ⟨a,_ | ⟨d,tail⟩⟩),h,eq⟩
    · contradiction
    · exact ⟨a,h,(List.cons.inj eq).1⟩
    · simp at eq
  · rintro ⟨a,h,rfl⟩
    exact ⟨[a],h,rfl⟩

end CharSet
end Ecma262.RegExp
