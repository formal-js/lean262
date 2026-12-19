module

public import Ecma262.IndexProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit.Fresh
open Number

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

private theorem decimal_digit (n : Nat) (u : Fin 65536) (mem : u ∈ digits decimal n) :
    48 ≤ u.val ∧ u.val ≤ 57 :=
  (Index.digit_facts _ _ (NumberFormat.spells_digits n)).1 _ (List.mem_map_of_mem mem)

private theorem no_ell_digits (n : Nat) : 108 ∉ digits decimal n := by
  intro mem
  have bad := decimal_digit _ _ mem
  contradiction

private theorem no_ell (w : Numeral) : 108 ∉ w.format decimal := by
  have absent := no_ell_digits w.s
  have first : 108 ∉ (digits decimal w.s).take 1 :=
    fun h => absent (List.mem_of_mem_take h)
  have rest : 108 ∉ (digits decimal w.s).drop 1 :=
    fun h => absent (List.mem_of_mem_drop h)
  have front : 108 ∉ (digits decimal w.s).take w.n.toNat :=
    fun h => absent (List.mem_of_mem_take h)
  have back : 108 ∉ (digits decimal w.s).drop w.n.toNat :=
    fun h => absent (List.mem_of_mem_drop h)
  rw [List.drop_one] at rest
  unfold Numeral.format
  dsimp only
  split
  · split
    · simp [absent,List.mem_replicate]
    · split <;> simp [front,back,absent,List.mem_replicate]
  · split <;> split <;> simp [first,rest,no_ell_digits]

private theorem digits_unique {i j : Nat} (eq : digits decimal i = digits decimal j) : i = j := by
  rw [← Index.fold_digits i,eq,Index.fold_digits]

theorem nat_int (n : Nat) :
    ofInt n = roundTicks false (n*scale) 1 (by decide) := by
  unfold ofInt
  rw [show decide ((n:Int) < 0) = false by simp]
  rfl

/-- If a decimal layout is an integer spelling, the point and exponent
branches cannot have been taken. The represented binary64 value is then
exactly the rounded integer named by those digits. -/
theorem integral_layout {w : Numeral} {m : Magnitude}
    (valid : w.represents decimal m) (text : w.format decimal = digits decimal j) :
    ofInt j = finite false m := by
  have noPoint : 46 ∉ digits decimal j := by
    intro mem
    have bad := decimal_digit _ _ mem
    contradiction
  have noE : 101 ∉ digits decimal j := by
    intro mem
    have bad := decimal_digit _ _ mem
    contradiction
  unfold Numeral.format at text
  dsimp only at text
  split at text
  · split at text
    next whole =>
      have lower : 10^(w.k-1) ≤ w.s := valid.2.1
      have positive := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lower
      rw [← Index.append_zeros positive] at text
      have eq := digits_unique text
      have rounded := valid.2.2.2
      simp only [show (-(w.n-w.k)).toNat = 0 by omega,Nat.pow_zero] at rounded
      rw [← eq,show w.n.toNat - w.k = (w.n - w.k).toNat by omega]
      rw [nat_int]
      exact rounded
    · rw [← text] at noPoint
      split at noPoint <;> simp at noPoint
  · rw [← text] at noE
    simp at noE


theorem not_length {x : Number} (render : Number.ToString x decimal s) :
    Key.str s ≠ lengthKey := by
  intro bad
  have mem : (108 : Fin 65536) ∈ s.val := by
    change Key.str s = Key.str _ at bad
    rw [Key.str.inj bad]
    decide
  cases x with
  | nan => rw [show s.val = [78,97,78] from render] at mem; contradiction
  | inf neg =>
    cases neg <;> simp [Number.ToString] at render <;> simp [render] at mem
  | finite neg m =>
    simp only [Number.ToString] at render
    split at render
    · simp [render] at mem
    · obtain ⟨w,_,_,eq⟩ := render
      cases neg <;> simp [eq,no_ell] at mem

/-- For every permitted decimal rendering, an array index denotes
precisely the original counter. This does not assume the counter is a
safe integer. The largest integer that may pass is 2^32 − 2. -/
theorem array_index {i j : Nat} (render : Number.ToString (ofInt i) decimal s) :
    Ordinary.arrayIndex (.str s) = some j ↔ i = j ∧ i < 2^32-1 := by
  let choice : NumericText.Choice := fun _ _ => false
  rw [Index.fast_path choice,Index.array_iff]
  constructor
  · rintro ⟨⟨s',eq,digitsEq⟩,bound⟩
    cases eq
    have rounded : ofInt i = ofInt j := by
      generalize e : ofInt i = x at render ⊢
      have positive : (∃ m, x = .finite false m) ∨ x = .inf false := by
        rw [← e,nat_int,roundTicks]
        dsimp only
        split
        · exact .inl ⟨_,rfl⟩
        · exact .inr rfl
      rcases positive with ⟨m,rfl⟩|rfl
      · simp only [Number.ToString] at render
        split at render
        next z =>
          have jz : j = 0 := by
            rw [← Index.fold_digits j,← digitsEq,render]; rfl
          rw [z,jz]; rfl
        · obtain ⟨w,rep,_,text⟩ := render
          exact (integral_layout rep (show w.format decimal = digits decimal j from
            text.symm.trans digitsEq)).symm
      · have bad := decimal_digit j 73 (by rw [← digitsEq,show
            s.val = [73,110,102,105,110,105,116,121] from render]; decide)
        contradiction
    obtain ⟨m,exactJ⟩ := Index.representable j (by omega)
    rw [Index.exact_integer exactJ,nat_int] at rounded
    have same := Index.integer_unique exactJ (by omega) rounded
    exact ⟨same,by omega⟩
  · rintro ⟨rfl,small⟩
    exact ⟨⟨s,rfl,Index.ofInt_digits i (by omega) render⟩,small⟩


theorem classification {i : Nat} (render : Number.ToString (ofInt i) decimal s) :
    Ordinary.arrayIndex (.str s) = if i < 2^32-1 then some i else none := by
  split
  next small => exact (array_index render).mpr ⟨rfl,small⟩
  next large =>
    cases eq : Ordinary.arrayIndex (.str s) with
    | none => rfl
    | some j => exact (large ((array_index render).mp eq).2).elim

private def FormatPost (h : Heap) : {α : Type} → Command α → Heap → Outcome α → Prop
  | _,.format _ _,final,out => final = h ∧ ∃ text, out = .ok text
  | _,_,_,_ => True

private theorem format_post {op : Command α} (cmd : Executes δ h op final out) :
    FormatPost h op final out := by
  cases cmd <;> first | exact True.intro | exact ⟨rfl,_,rfl⟩

theorem index_run (i : Nat) (δ : Dispatch) (h final : Heap) :
    Runs δ h (indexKey i) final out ↔
      final = h ∧ ∃ s, Number.ToString (ofInt i) decimal s ∧ out = .ok (.str s) := by
  constructor
  · intro proof
    cases proof with
    | step cmd tail =>
      have eq := format_post cmd
      simp only [FormatPost] at eq
      obtain ⟨rfl,⟨s,repr⟩,rfl⟩ := eq
      cases tail
      exact ⟨rfl,s,repr,rfl⟩
  · rintro ⟨rfl,s,repr,rfl⟩
    exact .step (.format repr) .done

end Ecma262.Runtime.DestructuringAudit.Fresh
