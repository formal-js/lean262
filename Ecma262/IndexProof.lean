module

public import Ecma262.IndexProof.Scanner
public import Ecma262.Runtime.TypedArray

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Index
open Number NumericText Ecma262.Runtime
set_option exponentiation.threshold 2200
set_option maxRecDepth 4096

/-- CanonicalNumericIndexString. The relation quantifies over the
permitted decimal renderings of the exact ToNumber result. -/
def Canonical (choice : Choice) (s : JSString) (answer : Option Number) : Prop :=
  if s.val = [45,48] then answer = some negZero
  else ∃ out, Number.ToString (stringToNumber choice s) decimal out ∧
    answer = (if out = s then some (stringToNumber choice s) else none)

theorem canonical_total (choice : Choice) (s : JSString) : ∃ a, Canonical choice s a := by
  unfold Canonical
  by_cases minus : s.val = [45,48]
  · exact ⟨_,by rw [ite_eq_left minus]⟩
  obtain ⟨out,repr⟩ := Number.ToString.total (stringToNumber choice s) decimal
  refine ⟨if out = s then some (stringToNumber choice s) else none,?_⟩
  rw [ite_eq_right minus]
  exact ⟨out,repr,rfl⟩

/-- A property name representing a nonnegative integer must have a
nonnegative sign (sign bit zero), even at zero. -/
def At (n : Number) (i : Nat) : Prop :=
  ∃ m, n = .finite false m ∧ ticks m = i*scale

/-- sec-object-type. The inclusive upper endpoints are different. -/
def IntegerIndex (choice : Choice) (key : Key) (i : Nat) : Prop :=
  ∃ s n, key = .str s ∧ Canonical choice s (some n) ∧ At n i ∧ i ≤ 2^53-1

def ArrayIndex (choice : Choice) (key : Key) (i : Nat) : Prop :=
  IntegerIndex choice key i ∧ i ≤ 2^32-2

def Spelling (key : Key) (i : Nat) : Prop :=
  ∃ s, key = .str s ∧ s.val = digits decimal i

theorem at_ofInt (i : Nat) (bound : i < 2^53) : At (ofInt i) i := by
  obtain ⟨m,eq⟩ := representable i (Nat.le_of_lt bound)
  exact ⟨_,exact_integer eq,eq⟩

theorem canonical_digits (choice : Choice) {s : JSString} (text : s.val = digits decimal i)
    (bound : i < 2^53) (a : Option Number) :
    Canonical choice s a ↔ a = some (ofInt i) := by
  have plain : s.val ≠ [45,48] := fun h => digits_not_minus _ (text.symm.trans h)
  rw [Canonical,ite_eq_right plain,scan_digits choice text bound]
  constructor
  · rintro ⟨out,render,rfl⟩
    exact ite_eq_left (Subtype.ext ((ofInt_digits i bound render).trans text.symm))
  · rintro rfl
    obtain ⟨out,render⟩ := Number.ToString.total (ofInt i) decimal
    exact ⟨out,render,(ite_eq_left (Subtype.ext ((ofInt_digits i bound render).trans text.symm))).symm⟩

theorem integer_iff (choice : Choice) (key : Key) (i : Nat) :
    IntegerIndex choice key i ↔ Spelling key i ∧ i < 2^53 := by
  constructor
  · rintro ⟨s,n,rfl,canon,⟨m,rfl,eq⟩,upper⟩
    have bound : i < 2^53 := by omega
    refine ⟨⟨s,rfl,?_⟩,bound⟩
    unfold Canonical at canon
    split at canon
    · simp [negZero] at canon
    obtain ⟨out,render,value⟩ := canon
    split at value
    next same =>
      rw [← Option.some.inj value,same] at render
      exact finite_digits eq bound render
    · contradiction
  · rintro ⟨⟨s,rfl,text⟩,bound⟩
    exact ⟨s,ofInt i,rfl,(canonical_digits choice text bound _).mpr rfl,at_ofInt i bound,by omega⟩

theorem array_iff (choice : Choice) (key : Key) (i : Nat) :
    ArrayIndex choice key i ↔ Spelling key i ∧ i < 2^32-1 := by
  rw [ArrayIndex,integer_iff]
  exact ⟨fun h => ⟨h.1.1,by omega⟩,fun h => ⟨⟨h.1,by omega⟩,by omega⟩⟩

theorem fast_path (choice : Choice) (key : Key) (i : Nat) :
    Ordinary.arrayIndex key = some i ↔ ArrayIndex choice key i := by
  rw [array_iff]
  cases key with
  | sym => simp [Ordinary.arrayIndex,Spelling]
  | str s =>
    simp only [Ordinary.arrayIndex,Spelling,Key.str.injEq,exists_eq_left']
    constructor
    · split
      next h => rintro eq; rw [← Option.some.inj eq]; exact ⟨h.2,h.1⟩
      · simp
    · rintro ⟨text,upper⟩
      rw [text,fold_digits,ite_eq_left ⟨upper,rfl⟩]

theorem typed_test (n : Number) (i : Nat) :
    typedIndex n = some i ↔
      n.isIntegral = true ∧ n ≠ negZero ∧ 0 ≤ n.intForBits ∧ n.intForBits.toNat = i := by
  by_cases integral : n.isIntegral = true
  · by_cases ok : n ≠ negZero ∧ 0 ≤ n.intForBits
    · have exact : typedIndex n = some n.intForBits.toNat := by
        unfold typedIndex guard
        rw [ite_eq_left integral,ite_eq_left ok]
        rfl
      rw [exact]
      exact ⟨fun h => ⟨integral,ok.1,ok.2,Option.some.inj h⟩, fun h => congrArg some h.2.2.2⟩
    · have fail : typedIndex n = none := by simp only [typedIndex,guard,integral,ok,ite_true,ite_false]; rfl
      rw [fail]
      exact ⟨nofun,fun h => False.elim (ok ⟨h.2.1,h.2.2.1⟩)⟩
  · have fail : typedIndex n = none := by simp only [typedIndex,guard,integral]; rfl
    simp [fail,integral]

theorem typed_index_iff (n : Number) (i : Nat) :
    typedIndex n = some i ↔ At n i := by
  rw [typed_test]
  cases n with
  | nan | inf => simp [At,isIntegral]
  | finite s m =>
    have pos : 0 < scale := by decide
    have exact : ticks m % scale = 0 → ticks m / scale * scale = ticks m :=
      fun h => Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
    cases s with
    | false =>
      constructor
      · rintro ⟨integral,_,_,value⟩
        change ticks m / scale = i at value
        have divisible : ticks m % scale = 0 := by simpa [isIntegral] using integral
        exact ⟨m,rfl,by rw [← value,exact divisible]⟩
      · rintro ⟨k,eq,value⟩
        have same := (Number.finite.inj eq).2
        subst k
        simp [isIntegral,intForBits,signed,negZero,value,Nat.mul_div_cancel i pos]
    | true =>
      refine ⟨?_,by simp [At]⟩
      rintro ⟨integral,nz,nonneg,_⟩
      have hm : m ≠ 0 := by simpa [negZero] using nz
      have divisible : ticks m % scale = 0 := by simpa [isIntegral] using integral
      let q := ticks m / scale
      change 0 ≤ -(q : Int) at nonneg
      have aux (v : Nat) (small : 0 ≤ -(v:Int)) : v = 0 := by omega
      have zero := aux q nonneg
      have he : q * scale = ticks m := exact divisible
      rw [zero,Nat.zero_mul] at he
      exact False.elim ((Nat.ne_of_gt (ticks_positive m hm)) he.symm)

theorem integer_index_iff (n : Number) :
    integerIndex n = true ↔ ∃ i, At n i ∧ i < 2^53 := by
  simp only [integerIndex,← typed_index_iff]
  cases typedIndex n <;> simp

theorem for_every_integer (choice : Choice) (i : Nat) (bound : i < 2^53) :
    ∃ key, IntegerIndex choice key i := by
  obtain ⟨out,render⟩ := Number.ToString.total (ofInt i) decimal
  exact ⟨.str out,(integer_iff _ _ _).mpr ⟨⟨out,rfl,ofInt_digits i bound render⟩,bound⟩⟩

theorem for_every_array_index (choice : Choice) (i : Nat) (bound : i < 2^32-1) :
    ∃ key, ArrayIndex choice key i := by
  obtain ⟨key,ok⟩ := for_every_integer choice i (by omega)
  exact ⟨key,ok,by omega⟩

theorem integer_unique_key {key other : Key} (h : IntegerIndex choice key i)
    (h' : IntegerIndex choice' other i) : key = other := by
  obtain ⟨⟨s,rfl,text⟩,_⟩ := (integer_iff _ _ _).mp h
  obtain ⟨⟨t,rfl,text'⟩,_⟩ := (integer_iff _ _ _).mp h'
  exact congrArg Key.str (Subtype.ext (text.trans text'.symm))

theorem integer_unique_value {key : Key} {i j : Nat} (h : IntegerIndex choice key i)
    (h' : IntegerIndex choice' key j) : i = j := by
  obtain ⟨⟨s,rfl,text⟩,_⟩ := (integer_iff _ _ _).mp h
  obtain ⟨⟨t,eq,text'⟩,_⟩ := (integer_iff _ _ _).mp h'
  cases eq
  have same := text.symm.trans text'
  rw [← fold_digits i,same,fold_digits]

private def FormatPost (h : Heap) : {α : Type} → Command α → Heap → Outcome α → Prop
  | _,.format _ _,h',out => h' = h ∧ ∃ text, out = .ok text
  | _,_,_,_ => True

private theorem format_post {op : Command α} (cmd : Executes δ h op h' out) :
    FormatPost h op h' out := by
  cases cmd <;> first | exact True.intro | exact ⟨rfl,_,rfl⟩

theorem canonical_runs (cfg : RealmOptions) (s : JSString) (δ : Dispatch) (h h' : Heap)
    (out : Outcome (Option Number)) :
    Runs δ h (interpret (canonicalNumericIndexString cfg s)) h' out ↔
      h' = h ∧ ∃ a, out = .ok a ∧ Canonical cfg.roundUp s a := by
  unfold canonicalNumericIndexString Canonical
  by_cases minus : s.val = [45,48]
  · simp only [minus,ite_true]
    constructor
    · intro run; cases run; exact ⟨rfl,_,rfl,rfl⟩
    · rintro ⟨rfl,a,rfl,rfl⟩; exact .done
  simp only [minus,ite_false]
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      have post := format_post cmd
      simp only [FormatPost] at post
      obtain ⟨rfl,⟨out,repr⟩,rfl⟩ := post
      cases tail; exact ⟨rfl,_,rfl,_,repr,rfl⟩
  · rintro ⟨rfl,a,rfl,s,repr,rfl⟩
    exact .step (.format repr) .done

/-- No quantifier over choices remains in this observation. Every
successful evaluation of the canonical-index operation gives the same
index classification for a given name, even if formatting is nonunique. -/
theorem canonical_index_iff (answer : Canonical choice s a) (i : Nat) :
    ((∃ n, a = some n ∧ At n i) ∧ i < 2^53) ↔ IntegerIndex choice (.str s) i := by
  constructor
  · rintro ⟨⟨n,rfl,atI⟩,bound⟩
    exact ⟨_,_,rfl,answer,atI,by omega⟩
  · intro h
    obtain ⟨⟨t,eq,text⟩,bound⟩ := (integer_iff _ _ _).mp h
    cases eq
    exact ⟨⟨_,(canonical_digits choice text bound _).mp answer,at_ofInt i bound⟩,bound⟩

theorem canonical_fast_path (answer : Canonical choice s a) (i : Nat) :
    Ordinary.arrayIndex (.str s) = some i ↔ a.bind typedIndex = some i ∧ i < 2^32-1 := by
  rw [fast_path choice,ArrayIndex,← canonical_index_iff answer]
  have bind : a.bind typedIndex = some i ↔ ∃ n, a = some n ∧ At n i := by
    cases a <;> simp [typed_index_iff]
  rw [bind]
  exact ⟨fun h => ⟨h.1.1,by omega⟩,fun h => ⟨⟨h.1,by omega⟩,by omega⟩⟩

theorem typed_key_iff (r : Realm) (δ : Dispatch) (h : Heap) (key : Key)
    (run : Runs δ h (typedArrayKey r key) h' (.ok a)) :
    a.any integerIndex = true ↔ ∃ i, IntegerIndex r.options.roundUp key i := by
  cases key with
  | sym =>
    cases run
    simp [IntegerIndex]
  | str s =>
    have observed := (canonical_runs r.options s δ h h' _).mp run
    obtain ⟨_,b,eq,answer⟩ := observed
    cases eq
    simp only [← canonical_index_iff answer]
    cases a <;> simp [integer_index_iff]

/-- The integer/property-key constructor used by indexed built-ins has
a unique possible name, independent of rendering choice. -/
theorem index_key_iff (choice : Choice) (δ : Dispatch) (h h' : Heap)
    (i : Nat) (bound : i < 2^53) (out : Outcome Key) :
    Runs δ h (indexKey i) h' out ↔
      h' = h ∧ ∃ key, out = .ok key ∧ IntegerIndex choice key i := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      have post := format_post cmd
      simp only [FormatPost] at post
      obtain ⟨rfl,⟨text,repr⟩,rfl⟩ := post
      cases tail
      exact ⟨rfl,.str text,rfl,(integer_iff _ _ _).mpr
        ⟨⟨text,rfl,ofInt_digits i bound repr⟩,bound⟩⟩
  · rintro ⟨rfl,key,rfl,ok⟩
    obtain ⟨text,repr⟩ := Number.ToString.total (ofInt i) decimal
    have keyEq := integer_unique_key ok ((integer_iff choice (.str text) i).mpr
      ⟨⟨text,rfl,ofInt_digits i bound repr⟩,bound⟩)
    rw [keyEq]
    exact .step (.format repr) .done

/-- The implementation's direct use of the numeric scanner and its format
request coincide with ToNumber then ToString in the abstract operation. -/
theorem canonical_steps (cfg : RealmOptions) (s : JSString) :
    canonicalNumericIndexString cfg s = (do
      if s.val = [45,48] then return some negZero
      let n ← toNumber cfg (.string s)
      let text ← toJSString cfg (.number n)
      return if text = s then some n else none) := by
  unfold canonicalNumericIndexString
  by_cases special : s.val = [45,48] <;> simp only [special,ite_true,ite_false] <;> rfl

theorem integer_conversion (cfg : RealmOptions) (ok : IntegerIndex choice (.str s) i) :
    toNumber cfg (.string s) = .done (ofInt i) ∧
    toIntegerOrInfinity cfg (.string s) = .done (.finite i) ∧
    toIndex cfg (.string s) = .done i := by
  obtain ⟨⟨t,eq,text⟩,bound⟩ := (integer_iff _ _ _).mp ok
  cases eq
  have count : toNumber cfg (.string s) = .done (ofInt i) := by
    change Eval.done (stringToNumber cfg.roundUp s) = _
    rw [scan_digits cfg.roundUp text bound]
  have integer : toIntegerOrInfinity cfg (.string s) = .done (.finite i) := by
    obtain ⟨m,eq⟩ := representable i (Nat.le_of_lt bound)
    rw [toIntegerOrInfinity,count,exact_integer eq]
    change Eval.done (Extended.finite (signed false (ticks m / scale))) = _
    rw [eq,Nat.mul_div_cancel _ (by decide : 0 < scale)]; rfl
  refine ⟨count,integer,?_⟩
  rw [toIndex,integer]
  simp only [show @Bind.bind Eval _ _ _ = @Eval.bind _ _ from rfl,Eval.bind]
  rw [ite_eq_left (by omega)]; rfl

/-- The numeric order used in array length updates is the key's index. -/
theorem array_conversion (cfg : RealmOptions) (ok : Ordinary.arrayIndex (.str s) = some i) :
    Ecma262.toUint32 cfg (.string s) = .done (ofInt i) ∧
    Number.toUint32 (ofInt i) = i := by
  obtain ⟨integer,bound⟩ := (fast_path cfg.roundUp _ _).mp ok
  obtain ⟨m,eq⟩ := representable i (by omega)
  have exactBits : (ofInt i).intForBits = (i:Int) := by
    rw [exact_integer eq,intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < scale)]
    rfl
  constructor
  · rw [Ecma262.toUint32,fixedNumber,(integer_conversion cfg integer).2.1]
    change Eval.done (ofInt ((i:Int) % 2^32)) = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [Number.toUint32,bits,exactBits,BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rfl

theorem bigint_not_less {n : Nat} (small : n < 2^53) :
    numericLess (.bigint n) (.number (.ofInt n)) = some false := by
  obtain ⟨m,magnitude,ticks⟩ := at_ofInt n small
  rw [magnitude,numericLess,Number.signed,ticks]
  simp

theorem integerIndex_zero (r : Realm) : IntegerIndex r.options.roundUp (key "0") 0 :=
  (integer_iff _ _ _).mpr ⟨⟨lit "0",rfl,by decide +kernel⟩,by decide⟩

theorem zero_spelling : Spelling (key "0") 0 := ⟨lit "0",rfl,by decide +kernel⟩

end Ecma262.Index
