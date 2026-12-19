module

public import Ecma262.RegExp.Executable.Sets.Operations
import Std.Data.HashMap
public import Std.Data.HashMap.Basic
import Std.Data.HashMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Executable

variable {m : Mode} {s : CharSet m}

/-- Short-circuiting search without allocating a list of all Unicode code
points. The remaining counter is the exact size of the unvisited domain. -/
private def scan {n : Nat} (p : Fin n → Bool) (i : Nat) : (left : Nat) → i + left = n → Bool
  | 0, _ => false
  | k+1, h => if p ⟨i,by omega⟩ then true else scan p (i+1) k (by omega)

private theorem scan_iff {n : Nat} (p : Fin n → Bool) (i left : Nat) (h : i + left = n) :
    scan p i left h = true ↔ ∃ x, i ≤ x.val ∧ p x = true := by
  induction left generalizing i with
  | zero =>
    constructor
    · intro h; contradiction
    · rintro ⟨x,bound,_⟩
      omega
  | succ left ih =>
    rw [scan]
    split
    · rename_i ok
      exact iff_of_true rfl ⟨⟨i,by omega⟩,Nat.le_refl _,ok⟩
    · rename_i bad
      rw [ih]
      constructor
      · rintro ⟨x,le,yes⟩
        exact ⟨x,by omega,yes⟩
      · rintro ⟨x,le,yes⟩
        have ne : x.val ≠ i := by
          intro eq
          exact bad (by rw [←show x = ⟨i,by omega⟩ from Fin.ext eq];exact yes)
        exact ⟨x,by omega,yes⟩

/-- Decide an existential over either the full code-point domain or
the code-unit domain, according to the regexp's mode. -/
def anyCharacter (p : m.Character → Bool) : Bool :=
  scan p 0 _ (Nat.zero_add _)

theorem anyCharacter_iff (p : m.Character → Bool) :
    anyCharacter (m := m) p = true ↔ ∃ x, p x = true := by
  simp [anyCharacter,scan_iff]

/-- Except for fixed points, each input is stored in exactly one bucket.
Keys are output characters and bucket values are their preimages. -/
private abbrev Index (n : Nat) := Std.HashMap Nat (List (Fin n))

private def entries (table : Index n) (y : Fin n) := table[y.val]?.getD []

private def insert (f : Fin n → Fin n) (table : Index n) (a : Fin n) : Index n :=
  let y := f a
  if a = y then table else table.insert y.val (a :: entries table y)

private theorem insert_iff (f : Fin n → Fin n) (table : Index n) (a x y : Fin n) :
    x ∈ entries (insert f table a) y ↔
      (x = a ∧ x ≠ f x ∧ f x = y) ∨ x ∈ entries table y := by
  unfold insert
  dsimp only
  split
  · rename_i h
    by_cases ha : x = a
    · subst x; simp [← h]
    · simp [ha]
  · rename_i h
    unfold entries
    simp only [Std.HashMap.getElem?_insert,beq_iff_eq,← Fin.ext_iff]
    by_cases ha : x = a
    · subst x
      by_cases hy : f a = y
      · subst y; simp [h]
      · simp [hy]
    · by_cases hy : f a = y <;> simp [ha,hy]

private def build (f : Fin n → Fin n) (table : Index n) : (k : Nat) → k ≤ n → Index n
  | 0,_ => table
  | k+1,h => build f (insert f table ⟨k,h⟩) k (by omega)

private theorem build_iff (f : Fin n → Fin n) (table : Index n) (k : Nat) (h : k ≤ n)
    (x y : Fin n) :
    x ∈ entries (build f table k h) y ↔
      (x.val < k ∧ x ≠ f x ∧ f x = y) ∨ x ∈ entries table y := by
  induction k generalizing table with
  | zero => simp [build]
  | succ k ih =>
    rw [build,ih,insert_iff]
    have eq : x = (⟨k,h⟩ : Fin n) ↔ x.val = k := Fin.ext_iff
    rw [eq]
    grind

private def inverse (f : Fin n → Fin n) : Index n := build f ∅ n (Nat.le_refl _)

private theorem inverse_iff (f : Fin n → Fin n) (x y : Fin n) :
    x ∈ entries (inverse f) y ↔ x ≠ f x ∧ f x = y := by
  rw [inverse,build_iff]
  simp [entries,x.isLt]

private def candidates (f : Fin n → Fin n) (table : Index n) (y : Fin n) : List (Fin n) :=
  if f y = y then y :: entries table y else entries table y

private theorem candidates_iff (f : Fin n → Fin n) (x y : Fin n) :
    x ∈ candidates f (inverse f) y ↔ f x = y := by
  unfold candidates
  split <;> simp only [List.mem_cons,inverse_iff] <;> grind

private def unicodeCache : Thunk (Index 1114112) := Thunk.mk fun _ => inverse simpleCaseFolding
private def bmpCache : Thunk (Index 65536) := Thunk.mk fun _ => inverse canonicalizeBMP

private def foldIndex : (m : Mode) → Index (if m == .bmp then 65536 else 1114112)
  | .bmp => bmpCache.get
  | .unicode | .unicodeSets => unicodeCache.get

private theorem cached (f : Fin n → Fin n) (x y : Fin n) :
    x ∈ candidates f (Thunk.mk fun _ => inverse f).get y ↔ f x = y := candidates_iff f x y

private theorem foldCandidates_iff (x y : m.Character) :
    x ∈ candidates (canonicalize m true) (foldIndex m) y ↔ canonicalize m true x = y := by
  cases m with
  | bmp => exact cached canonicalizeBMP x y
  | unicode => exact cached simpleCaseFolding x y
  | unicodeSets => exact cached simpleCaseFolding x y

private structure Fibers (f : m.Character → m.Character) where
  any : m.Character → (m.Character → Bool) → Bool
  correct : ∀ y p, any y p = true ↔ ∃ x, f x = y ∧ p x = true

private def allFibers (f : m.Character → m.Character) : Fibers (m := m) f where
  any y p := anyCharacter (m := m) fun x => f x == y && p x
  correct y p := by simp only [anyCharacter_iff,Bool.and_eq_true,beq_iff_eq]

private def canonicalFibers (m : Mode) : Fibers (m := m) (canonicalize m true) where
  any y p := (candidates (canonicalize m true) (foldIndex m) y).any p
  correct y p := by simp only [List.any_eq_true,foldCandidates_iff (m := m)]

/-- Enumerate only branches compatible with this particular output,
feeding the membership test a complete preimage in source order. -/
private def preimage {f : m.Character → m.Character} (fib : Fibers (m := m) f)
    (accept : List m.Character → Bool) :
    List m.Character → Bool
  | [] => accept []
  | y :: ys => fib.any y fun x => preimage fib (fun xs => accept (x :: xs)) ys

private theorem preimage_iff {f : m.Character → m.Character} (fib : Fibers (m := m) f)
    (accept : List m.Character → Bool) (ys : List m.Character) :
    preimage fib accept ys = true ↔ ∃ xs, accept xs = true ∧ xs.map f = ys := by
  induction ys generalizing accept with
  | nil => simp [preimage]
  | cons y ys ih =>
    rw [preimage,fib.correct]
    simp only [ih]
    constructor
    · rintro ⟨x,rfl,xs,ok,rfl⟩
      exact ⟨x::xs,ok,rfl⟩
    · rintro ⟨_|⟨x,xs⟩,ok,eq⟩
      · contradiction
      · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨x,rfl,xs,ok,rfl⟩

private def search {f : m.Character → m.Character} (fib : Fibers (m := m) f)
    (v : View s) (ys : List m.Character) : Bool :=
  if m != .unicodeSets && ys.length != 1 then false
  else if ys.map f == ys && @decide _ (v.member ys) then true
  else preimage fib (fun xs => @decide _ (v.member xs)) ys

private theorem search_iff {f : m.Character → m.Character} (fib : Fibers (m := m) f)
    (v : View s) (ys : List m.Character) :
    search fib v ys = true ↔ (s.image f).mem ys := by
  unfold search
  split
  · rename_i h
    simp only [Bool.and_eq_true,bne_iff_ne] at h
    exact iff_of_false (by decide) (fun hit => ((s.image f).admissible _ hit).elim h.1 h.2)
  · split
    · rename_i h
      obtain ⟨eq,mem⟩ := Bool.and_eq_true_iff.mp h
      exact iff_of_true rfl ⟨ys,@of_decide_eq_true _ (v.member ys) mem,beq_iff_eq.mp eq⟩
    · simp only [preimage_iff,decide_eq_true_eq,CharSet.image]

private theorem singletonImage (f : m.Character → m.Character) (x : m.Character) :
    (CharSet.singleton (m := m) x).image f = .singleton (f x) := by
  apply CharSet.ext
  intro ys
  constructor
  · rintro ⟨_|⟨a,_|⟨b,bs⟩⟩,mem,rfl⟩
    · contradiction
    · change a = x at mem
      subst a
      exact rfl
    · contradiction
  · cases ys with
    | nil => intro h; contradiction
    | cons y ys =>
      cases ys with
      | nil => exact fun h => ⟨[x],rfl,by rw [show y = f x from h];rfl⟩
      | cons => intro h; contradiction

/-- A computable view of the original extensional image, including the
empty string. A certified singleton needs no search. -/
private def imageWith {f : m.Character → m.Character} (fib : Fibers (m := m) f) (v : View s) : View (s.image f) :=
  match v.unique with
  | some ⟨some x,h⟩ =>
    let eq : s.image f = .singleton (f x) := by rw [(h x).mp rfl,singletonImage]
    let point := singleton (m := m) (f x)
    { member := fun ys => @decidable_of_iff _ _ (by rw [eq]) (point.member ys)
      unique := some (one _ eq) }
  | _ => ⟨fun ys => decidable_of_iff (search fib v ys = true) (search_iff fib v ys),none⟩

/-- Arbitrary functions have finite fibers in every regexp mode. -/
def image (f : m.Character → m.Character) (v : View s) : View (s.image f) :=
  imageWith (allFibers (m := m) f) v

/-- A sparse inverse of Canonicalize, shared between calls in the same
mode and between the two Unicode modes. Only nontrivial searches force
the cache. The finite search above handles arbitrary character maps. -/
def canonicalImage (v : View s) : View (s.image (canonicalize m true)) :=
  imageWith (canonicalFibers m) v

end Ecma262.RegExp.Executable
