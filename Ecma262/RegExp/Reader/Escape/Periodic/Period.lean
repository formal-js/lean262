module

public import Ecma262.RegExp.Reader.Escape.Periodic.Meaning

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar

/-- Lengths here count characters in the pattern's matching mode.
Width is distinct from the number of code units needed to print it. -/
def Period (ps : List Nat) (width : Nat) : Prop :=
  ∃ block n, width = List.length block ∧ 0 < width ∧ 2 ≤ n ∧ ps = copies block n

def test (ps : List Nat) (width : Nat) : Bool :=
  decide (0 < width) && decide (2 ≤ ps.length / width) && ps.length % width == 0 &&
    ps == copies (ps.take width) (ps.length / width)

theorem first_copy {xs : List Nat} {n : Nat} (pos : 0 < n) :
    (copies xs n).take xs.length = xs := by
  cases n with
  | zero => contradiction
  | succ n => rw [copies_succ,List.take_left]

theorem test_iff {ps : List Nat} {width : Nat} : test ps width = true ↔ Period ps width := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨pos,twice⟩,_⟩,same⟩
    have size := (Nat.le_div_iff_mul_le pos).mp twice
    exact ⟨_,_,by rw [List.length_take,Nat.min_eq_left (by omega)],pos,twice,same⟩
  · rintro ⟨xs,n,rfl,pos,many,rfl⟩
    rw [copies_length,Nat.mul_div_cancel _ pos,Nat.mul_mod_left,first_copy (by omega)]
    exact ⟨⟨⟨pos,many⟩,rfl⟩,rfl⟩

def scan (ps : List Nat) (width : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if test ps width then some width else scan ps (width+1) n

theorem scan_some {ps : List Nat} {start count width : Nat} :
    scan ps start count = some width ↔
      start ≤ width ∧ width < start + count ∧ Period ps width ∧
      ∀ w, start ≤ w → w < width → ¬Period ps w := by
  induction count generalizing start with
  | zero => simp [scan]; omega
  | succ count ih =>
    rw [scan]
    split
    · rename_i pass
      have certified := test_iff.mp pass
      rw [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.le_refl _,by omega,certified,by intros; omega⟩
      · rintro ⟨lo,_,_,minimal⟩
        have no : ¬ start < width := fun h => minimal _ (Nat.le_refl _) h certified
        omega
    · rename_i fail
      rw [ih]
      have absent := mt test_iff.mpr fail
      constructor
      · rintro ⟨lo,hi,valid,minimal⟩
        refine ⟨by omega,by omega,valid,?_⟩
        intro w h g
        by_cases eq : w = start
        · exact eq ▸ absent
        · exact minimal w (by omega) g
      · rintro ⟨lo,hi,valid,minimal⟩
        have ne : start ≠ width := by rintro rfl; exact absent valid
        exact ⟨by omega,by omega,valid,fun w h => minimal w (by omega)⟩

def period (ps : List Nat) := scan ps 1 (ps.length / 2)

theorem period_iff {ps : List Nat} {width : Nat} :
    period ps = some width ↔ Period ps width ∧ ∀ w, w < width → ¬Period ps w := by
  rw [period,scan_some]
  constructor
  · rintro ⟨_,_,ok,minimal⟩
    refine ⟨ok,fun w h p => minimal w ?_ h p⟩
    obtain ⟨_,_,_,pos,_⟩ := p
    exact pos
  · rintro ⟨h,minimal⟩
    refine ⟨?_,?_,h,fun w _ => minimal w⟩
    · obtain ⟨_,_,_,pos,_⟩ := h; exact pos
    · obtain ⟨block,n,rfl,_,twice,rfl⟩ := h
      rw [copies_length]
      have size := Nat.mul_le_mul_right block.length twice
      omega

def compact (ps : List Nat) : Option JSString := do
  let width ← period ps
  let pieces ← (ps.take width).mapM Mixed.Segments.letter
  fromUnits (grouped pieces.flatten (ps.length / width))


theorem scan_none {ps : List Nat} {start count : Nat} :
    scan ps start count = none ↔ ∀ w, start ≤ w → w < start + count → ¬ Period ps w := by
  induction count generalizing start with
  | zero => simp only [scan,iff_true_left]; intros; omega
  | succ count ih =>
    rw [scan]
    split
    · rename_i pass
      simp only [reduceCtorEq]
      constructor
      · intro h; cases h
      · exact fun bad => bad start (Nat.le_refl _) (by omega) (test_iff.mp pass)
    · rename_i fail
      rw [ih]
      constructor
      · intro missed w lo hi
        by_cases eq : start = w
        · subst w; exact mt test_iff.mpr fail
        · exact missed w (by omega) (by omega)
      · exact fun missed w lo hi => missed w (by omega) (by omega)

theorem no_period {ps : List Nat} :
    period ps = none ↔ ∀ w, ¬Period ps w := by
  rw [period,scan_none]
  constructor
  · intro missed w p
    refine missed w ?_ ?_ p
    · obtain ⟨_,_,_,pos,_⟩ := p;exact pos
    · obtain ⟨xs,n,rfl,_,twice,rfl⟩ := p
      rw [copies_length]
      have size := Nat.mul_le_mul_right xs.length twice
      omega
  · exact fun h w _ _ => h w

theorem two {x y n : Nat} (different : x ≠ y) (many : 2 ≤ n) :
    period (copies [x,y] n) = some 2 := by
  apply period_iff.mpr
  refine ⟨⟨[x,y],n,rfl,by decide,many,rfl⟩,?_⟩
  rintro w short ⟨xs,m,rfl,pos,twice,e⟩
  rcases xs with _|⟨z,_|⟨u,us⟩⟩
  · contradiction
  · rcases m with _|_|m <;> try omega
    rcases n with _|n <;> try omega
    rw [copies_succ,copies_succ [z],copies_succ [z]] at e
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at e
    exact different (e.1.trans e.2.1.symm)
  · simp at short; omega

theorem proposal {block : List Nat} {n : Nat} {pieces : List Units}
    (shortest : period (copies block n) = some block.length)
    (positive : 0 < n) (body : block.mapM Mixed.Segments.letter = some pieces) :
    compact (copies block n) = fromUnits (grouped pieces.flatten n) := by
  obtain ⟨⟨_,_,_,size,_⟩,_⟩ := period_iff.mp shortest
  simp only [compact,shortest,Option.bind_eq_bind,Option.bind,first_copy positive,
    copies_length,Nat.mul_div_cancel _ size,body]

end Ecma262.RegExp.Reader.Respell.Periodic
