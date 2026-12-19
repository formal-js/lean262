module

public import Ecma262.NumberRendering.Choose.Grid

@[expose] public section

namespace Ecma262.Number
namespace Rendering.Search
namespace Frame

variable {b : Radix} {m : Magnitude} (f : Frame b m)

/-- A tighter initial upper bound for decimal and larger radices. -/
def ceiling (b : Radix) : Nat := if 2^53 < b.val^16 then 17 else 55

theorem ceiling_le (b : Radix) : ceiling b ≤ 55 := by unfold ceiling; split <;> decide

theorem ceiling_works (nz : m ≠ 0) : f.works (ceiling b) = true := by
  obtain ⟨w,ok⟩ := Numeral.shortest_exists b m nz
  refine f.complete ok.1 ?_ (ceiling_le b) nz
  unfold ceiling
  split
  next fine => exact ok.precision nz 16 fine
  · exact ok.digits_bound nz

/-- Binary search for the first precision that round-trips. The one-digit
case, including every exact radix power, needs just a single probe. -/
def precision : Nat :=
  if f.works 1 then 1 else boundary f.works 1 (ceiling b) + 1

theorem precision_spec (nz : m ≠ 0) :
    f.works f.precision = true ∧ f.precision ≤ 55 ∧
      ∀ w : Numeral, w.represents b m → f.precision ≤ w.k := by
  unfold precision
  split
  next single => exact ⟨single,by decide,fun _ h => h.1⟩
  next longer =>
    have large : 1 < ceiling b := by unfold ceiling; split <;> decide
    obtain ⟨_,upper,miss,hit⟩ :=
      boundary_spec f.works 1 (ceiling b) large (by simpa using longer) (f.ceiling_works nz)
    have bound := ceiling_le b
    refine ⟨hit,by omega,?_⟩
    intro w rep
    apply Nat.le_of_not_lt
    intro short
    have clash := f.complete rep (Nat.le_of_lt_succ short) (by omega) nz
    rw [clash] at miss
    exact Bool.noConfusion miss

def choose (nz : m ≠ 0) : { w : Numeral // w.Shortest b m } :=
  let k := f.precision
  have proof := f.precision_spec nz
  have valid := f.sound proof.1 proof.2.1
  ⟨f.candidate k,valid.1,fun w h => Nat.le_trans valid.2 (proof.2.2 w h)⟩

end Frame
end Rendering.Search

/-- Executable choice for step 5 of Number::toString. Both searches are
bounded by the proved representation range. No floating-point operations
or precomputed digit tables are used. -/
def Numeral.chooseShortest (b : Radix) (m : Magnitude) (nz : m ≠ 0) :
    { w : Numeral // w.Shortest b m } :=
  (Rendering.Search.prepare b m nz).choose nz

/-- A certified executable choice of a complete rendering, including the
sign or the exceptional text when applicable. -/
def chooseString (x : Number) (b : Radix) : { s : JSString // x.ToString b s } :=
  match x with
  | .nan => ⟨⟨[78,97,78],by decide⟩,rfl⟩
  | .inf neg =>
    ⟨⟨(if neg then [45] else []) ++ [73,110,102,105,110,105,116,121],
      by cases neg <;> decide⟩,rfl⟩
  | .finite neg m =>
    if nz : m = 0 then ⟨⟨[48],by decide⟩,by simp [ToString,nz]⟩
    else
      let w := Numeral.chooseShortest b m nz
      ⟨w.property.output nz neg,w.property.realizes nz neg⟩

end Ecma262.Number
