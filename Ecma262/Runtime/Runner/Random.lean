module

public import Ecma262.MathBoundary
public import Ecma262.RoundingProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Random
open Number Number.Rounding
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

abbrev Half := Fin (2^26)
abbrev Word := Fin (2^52)

/-- The grid spacing is 2⁻⁵². Expressed as an integer multiple of
the least binary64 subnormal, one step is 2¹⁰²². -/
def unit (x : Word) := roundTicks false (x.val * 2^1022) 1 (by decide)

theorem below (x : Word) : x.val * 2^1022 < scale :=
  Nat.mul_lt_mul_of_pos_right x.isLt (show 0 < 2^1022 by decide)

theorem exact (x : Word) : ∃ m, unit x = .finite false m ∧ ticks m = x.val * 2^1022 := by
  let a := x.val * 2^1022
  let s := a.log2 - 52
  let q := a / 2^s
  have range := significand_range a
  have small : a < 2^1074 := below x
  have step : s ≤ 1022 := by
    by_cases z : a = 0
    · simp [s,z]
    have := (Nat.log2_lt z).mpr small
    unfold s; omega
  have gridEq : grid (s*2^52+q) = a := by
    rw [grid_block _ _ range.1 (Nat.le_of_lt range.2)]
    exact Nat.div_mul_cancel (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 step) x.val)
  have fits : s*2^52+q < limit := by
    have : q < 2^53 := range.2
    exact (show ∀ i j : Nat, i ≤ 1022 → j < 2^53 → i*2^52+j < 2047*2^52 by omega) s q step this
  let m : Magnitude := ⟨_,fits⟩
  have tick : ticks m = x.val * 2^1022 := gridEq
  exact ⟨m,by rw [unit,← tick,round_ticks_identity],tick⟩

theorem range (x : Word) : Math.negative (unit x) = false ∧ (unit x).lessThan one = some true := by
  obtain ⟨m,eq,t⟩ := exact x
  rw [eq]
  refine ⟨rfl,?_⟩
  change some (decide ((ticks m : Int) < (scale : Int))) = some true
  rw [t]
  exact congrArg some (decide_eq_true (Int.ofNat_lt.mpr (below x)))

theorem unique {a b : Word} (eq : unit a = unit b) : a = b := by
  obtain ⟨m,one,u⟩ := exact a
  obtain ⟨n,two,v⟩ := exact b
  rw [one,two] at eq
  cases eq
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2^1022) (u.symm.trans v))

def splitWord (x : Word) : Half × Half :=
  (⟨x.val / 2^26,by omega⟩,⟨x.val % 2^26,by omega⟩)

def joinWord (x : Half × Half) : Word := ⟨x.2.val + 2^26*x.1.val,by omega⟩

theorem split_join (x : Half × Half) : splitWord (joinWord x) = x := by
  ext <;> simp [splitWord,joinWord] <;> omega

theorem join_split (x : Word) : joinWord (splitWord x) = x :=
  Fin.ext (Nat.mod_add_div _ _)

def roundKey (seed : Nat) (x : Half) : Half :=
  let a := (x.val + seed) % 2^26
  let b := ((a ^^^ (a >>> 13)) * 0x2c1b3c6d) % 2^26
  let c := ((b ^^^ (b >>> 11)) * 0x297a2d39) % 2^26
  ⟨(c ^^^ (c >>> 13)) % 2^26,Nat.mod_lt _ (by decide)⟩

def step (k : Nat) (x : Half × Half) : Half × Half :=
  (x.2,x.1 + roundKey k x.2)

def undo (k : Nat) (x : Half × Half) : Half × Half :=
  (x.2 - roundKey k x.1,x.1)

theorem plus_minus (x y : Half) : x + y - y = x := by
  apply Fin.ext
  simp only [Fin.val_sub,Fin.val_add]
  omega

theorem minus_plus (x y : Half) : x - y + y = x := by
  apply Fin.ext
  simp only [Fin.val_sub,Fin.val_add]
  omega

theorem undo_step (k : Nat) (x : Half × Half) : undo k (step k x) = x := by
  simp [step,undo,plus_minus]

theorem step_undo (k : Nat) (x : Half × Half) : step k (undo k x) = x := by
  simp [step,undo,minus_plus]

def shuffle (seed : Nat) : Nat → Half × Half → Half × Half
  | 0, x => x
  | n+1, x => step (seed + 0x9e3779b9*n) (shuffle seed n x)

def unshuffle (seed : Nat) : Nat → Half × Half → Half × Half
  | 0, x => x
  | n+1, x => unshuffle seed n (undo (seed + 0x9e3779b9*n) x)

theorem unshuffle_shuffle (seed n : Nat) (x : Half × Half) :
    unshuffle seed n (shuffle seed n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shuffle,unshuffle,undo_step,ih]

theorem shuffle_unshuffle (seed n : Nat) (x : Half × Half) :
    shuffle seed n (unshuffle seed n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [unshuffle,shuffle,ih,step_undo]

def mix (seed : Nat) (x : Word) := joinWord (shuffle seed 10 (splitWord x))
def unmix (seed : Nat) (x : Word) := joinWord (unshuffle seed 10 (splitWord x))

theorem unmix_mix (seed : Nat) (x : Word) : unmix seed (mix seed x) = x := by
  unfold mix unmix
  rw [split_join,unshuffle_shuffle,join_split]

theorem mix_unmix (seed : Nat) (x : Word) : mix seed (unmix seed x) = x := by
  unfold mix unmix
  rw [split_join,shuffle_unshuffle,join_split]

/-- Realm identifiers are arbitrary naturals. Truncating them to a
machine word would eventually assign two realms the same stream. -/
def digit (realm : Nat) : Nat → Word
  | 0 => ⟨realm % 2^52,Nat.mod_lt _ (by decide)⟩
  | k+1 => if realm = 0 then 0 else digit (realm / 2^52) k

theorem zero_digit (k : Nat) : digit 0 k = 0 := by
  cases k <;> rfl

theorem next_digit (r k : Nat) : digit r (k+1) = digit (r / 2^52) k := by
  rw [digit]
  split
  · subst r; simp [zero_digit]
  · rfl

theorem digits_identify (a b : Nat) (same : ∀ k, digit a k = digit b k) : a = b := by
  suffices aux : ∀ n x y : Nat, x+y ≤ n → (∀ k, digit x k = digit y k) → x = y from
    aux (a+b) a b (by omega) same
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro x y bound agree
    by_cases z : x + y = 0
    · omega
    have rem : x % 2^52 = y % 2^52 := congrArg Fin.val (agree 0)
    have quot := ih (x/2^52) (y/2^52) (by omega) (fun k => by
      rw [← next_digit,← next_digit,agree])
    omega

private theorem add_sub (a b : Word) : a + b - b = a := by
  apply Fin.ext
  simp only [Fin.val_sub,Fin.val_add]
  omega

private theorem sub_add (a b : Word) : a - b + b = a := by
  apply Fin.ext
  simp only [Fin.val_sub,Fin.val_add]
  omega

/-- Each block has a realm-dependent keyed permutation. Translate it
so the first input to the outer permutation is the current realm digit. -/
def block (seed realm k : Nat) (x : Word) : Word :=
  let key := seed + realm + k * 0x85ebca6b
  mix seed ((mix key x - mix key 0) + digit realm k)

def locate (seed realm k : Nat) (y : Word) : Word :=
  let key := seed + realm + k * 0x85ebca6b
  unmix key ((unmix seed y - digit realm k) + mix key 0)

theorem locate_block (s r k : Nat) (x : Word) : locate s r k (block s r k x) = x := by
  simp only [locate,block,unmix_mix,add_sub,sub_add]

theorem block_locate (s r k : Nat) (y : Word) : block s r k (locate s r k y) = y := by
  simp only [locate,block,mix_unmix,sub_add,add_sub]

theorem first (s r k : Nat) : block s r k 0 = mix s (digit r k) := by
  have cancel (x y : Word) : x - x + y = y := by
    apply Fin.ext
    simp only [Fin.val_sub,Fin.val_add]
    omega
  simp only [block,cancel]

def sample (seed realm index : Nat) : Number :=
  unit (block seed realm (index / 2^52) ⟨index % 2^52,Nat.mod_lt _ (by decide)⟩)

theorem indexed (s r k : Nat) (i : Word) :
    sample s r (i.val + 2^52*k) = unit (block s r k i) := by
  have hi : i.val < 2^52 := i.isLt
  simp only [sample,Nat.add_mul_div_left _ _ (by decide : 0 < 2^52),
    Nat.div_eq_of_lt hi,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

/-- Exact discrete uniformity over each aligned block. Every grid
point occurs once, at the explicitly computable inverse position. -/
theorem uniform (s r k : Nat) (i y : Word) :
    sample s r (i.val + 2^52*k) = unit y ↔ i = locate s r k y := by
  rw [indexed]
  constructor
  · intro same
    rw [← unique same,locate_block]
  · rintro rfl
    rw [block_locate]

theorem distinct (s a b : Nat) (ne : a ≠ b) :
    ∃ i, sample s a i ≠ sample s b i := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply digits_identify
  intro k
  have same : sample s a ((0 : Word).val + 2^52*k) = sample s b ((0 : Word).val + 2^52*k) :=
    Classical.byContradiction fun diff => none ⟨_,diff⟩
  rw [indexed,indexed,first,first] at same
  have eq := congrArg (unmix s) (unique same)
  rwa [unmix_mix,unmix_mix] at eq

def streams (seed : Nat) : Math.RandomStreams Nat where
  stream := sample seed
  range _ _ := range _
  distinct := distinct seed

/-- Reproducible test host. This is a deterministic pseudorandom
sequence. Applications can supply their own seed or host policy. -/
def testSource := streams 0x243f6a88

end Ecma262.Runtime.Runner.Random
