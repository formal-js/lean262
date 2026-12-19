import Ecma262.Runtime.NumberAudit
import Checks.NumberFormatting
import Checks.Constructors

namespace Checks.NumberAudit
open Ecma262 Runtime RealmLayout RealmStages NumberFormat
open Runtime.NumberAudit
open WeakConstructors (enter)
open NumberFormatting
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {args : List Value}
  {fn err o : ObjectId} {op : Runtime.NumberAudit.Method} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {recv v arg : Value} {x y : Number}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem negative_tie (installed : Installed r h) :
    Runs dispatch h (publicCall r .fixed (.number (.finite true half)) []) h
      (.ok (.string (lit "-1"))) := by
  apply installed.direct (x := .finite true half) (y := .nan) (.inl rfl) rfl
  intro start
  change render (signed true half (FixedLayout half 0)) start start _
  refine ⟨rfl,_,⟨[49],(fixed_layout_iff ..).mpr ?_,rfl⟩,rfl⟩
  rw [fixedUnits,halfway_fixed,digits_single (by decide)]
  rfl

theorem publicity (p : Policies) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      Installed r b.heap ∧
      let x := Number.finite true half
      Runs (ecmaDispatch r opts host policy) b.heap
        (invokeValue r (.number x) (key "toFixed") [])
        (b.heap.set ⟨b.next⟩ (Runtime.NumberAudit.box r x)) (.ok (.string (lit "-1"))) := by
  intro r
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have installed : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  refine ⟨_,_,boot,installed,?_⟩
  intro x
  have space := boot.free ⟨b.next⟩ (Nat.le_refl _)
  exact (installed.primitive (op := .fixed)).mpr
    ⟨_,space,negative_tie (installed.fresh space _)⟩

theorem rollover (installed : Installed r h) :
    Runs dispatch h (publicCall r .exponential (.number (.finite false nineAndHalf))
      (.null :: args)) h (.ok (.string (lit "1e+1"))) := by
  apply installed.direct (x := .finite false nineAndHalf) (y := .zero) (.inl rfl) rfl
  intro start
  change render (signed false nineAndHalf (ExponentialLayout nineAndHalf 0)) start start _
  refine ⟨rfl,_,⟨[49,101,43,49],(exponential_layout_iff ..).mpr ?_,rfl⟩,rfl⟩
  simp only [exponentialUnits, parts,ite_eq_right (show nineAndHalf ≠ 0 by decide), halfway_carry,
    scientific,digits_single (n := 1) (by decide)]
  change _ = _ ++ digits decimal 1
  rw [digits_single (by decide)]
  rfl

theorem negative_zero (installed : Installed r h) :
    let n := Number.finite true 0
    Runs dispatch h (publicCall r .precision (.number n) [.number (.ofInt 3)]) h
      (.ok (.string (lit "0.00"))) ∧
    Runs dispatch h (publicCall r .value (.number n) args) h (.ok (.number n)) := by
  intro n
  constructor
  · apply installed.direct (x := n) (y := .ofInt 3) (.inl rfl) rfl
    intro start
    change render (signed true 0 (PrecisionLayout 0 3)) start start _
    exact ⟨rfl,_,⟨[48,46,48,48],(precision_layout_iff _ _ (by decide) _).mpr precision_zero.symm,
      rfl⟩,rfl⟩
  · apply installed.direct (x := n) (y := .nan) (.inl rfl) rfl
    exact fun _ => ⟨rfl,rfl⟩

/-- The same infinite argument triggers RangeError in toFixed and is
ignored after conversion for the two other decimal precision operations. -/
theorem nonfinite_order (installed : Installed r h) (space : h.objects err = none) :
    let bad := Value.number (.inf false) :: args
    Runs dispatch h (publicCall r .fixed (.number .nan) bad)
      (h.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) ∧
    Runs dispatch h (publicCall r .exponential (.number .nan) bad) h (.ok (.string (lit "NaN"))) ∧
    Runs dispatch h (publicCall r .precision (.number .nan) bad) h (.ok (.string (lit "NaN"))) := by
  intro bad
  obtain ⟨f,link⟩ := installed.methods .fixed
  refine ⟨?_,?_,?_⟩
  · exact installed.range (args := bad) (x := .nan) (mid := enter h r f) (y := .inf false)
      link (.inl rfl) ⟨rfl,rfl⟩ (fun a => a) space
  · apply installed.direct (x := .nan) (y := .inf false) (.inl rfl) rfl
    exact fun _ => ⟨rfl,lit "NaN",rfl,rfl⟩
  · apply installed.direct (x := .nan) (y := .inf false) (.inl rfl) rfl
    exact fun _ => ⟨rfl,lit "NaN",rfl,rfl⟩

theorem rejects_before_nonfinite (installed : Installed r h) (space : h.objects err = none)
    (s : SymbolId) (z : Int) (operation : op ∈ [.exponential,.fixed,.precision,.string])
    (bad : arg = .symbol s ∨ arg = .bigint z) :
    Runs dispatch h (publicCall r op (.number x) (arg :: args))
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply installed.fail_conversion (x := x) (.inl rfl) _ space
  simp only [List.mem_cons,List.not_mem_nil,or_false] at operation
  rcases operation with rfl|rfl|rfl|rfl <;> rcases bad with rfl|rfl <;> rfl

theorem locale_arguments (installed : Installed r h) (brand : unboxed h recv x) :
    ∃ v, Runs dispatch h (publicCall r .locale recv args) h (.ok v) := by
  obtain ⟨f,link⟩ := installed.methods .locale
  exact installed.accepted (args := args) (mid := enter h r f) (y := .nan)
    link brand ⟨rfl,rfl⟩ trivial

theorem prototype_positive_zero (installed : Installed r h) :
    Runs dispatch h (invokeValue r (.object r.numberProto) (key "valueOf") args)
      h (.ok (.number .zero)) :=
  installed.direct (op := .value) (args := args) (y := .nan) installed.prototype
    rfl (fun _ => ⟨rfl,rfl⟩)

/-- toString applies SnapToInteger(~truncate~) and still validates the
radix on a NaN receiver. 2.5 rounds toward zero to a valid radix. -/
def twoAndHalf : Number := .finite false ⟨0x4004000000000000, by decide⟩

theorem radix_truncation (installed : Installed r h) :
    Runs dispatch h (publicCall r .string (.number x) [.number twoAndHalf]) h (.ok v) ↔
    ∃ text, x.ToString ⟨2,by decide⟩ text ∧ v = .string text := by
  constructor
  · intro go
    obtain ⟨_,link⟩ := installed.methods .string
    obtain ⟨_,_,_,brand,step,_,answer,_⟩ := (installed.success link).mp go
    simp [unboxed] at brand
    subst_vars
    change ReferenceRecords.success twoAndHalf _ _ _ at step
    obtain ⟨rfl,eq⟩ := step
    cases eq
    change standard _ ⟨2,by decide⟩ _ _ _ at answer
    obtain ⟨_,text,spelling,eq⟩ := answer
    exact ⟨_,spelling,Except.ok.inj eq⟩
  · rintro ⟨text,repr,rfl⟩
    apply installed.direct (x := x) (y := twoAndHalf) (.inl rfl) rfl
    exact fun _ => ⟨rfl,_,repr,rfl⟩

theorem radix_nan (installed : Installed r h) (space : h.objects err = none) :
    Runs dispatch h (publicCall r .string (.number .nan) [.number .nan])
      (h.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨f,link⟩ := installed.methods .string
  exact installed.range (args := [.number .nan]) (x := .nan) (mid := enter h r f) (y := .nan)
    link (.inl rfl) ⟨rfl,rfl⟩ (by simp [allowed,argument,Number.isFinite]) space

open Number.Rendering

def big : Magnitude := ⟨1090 * 2^52,by decide⟩
def tiny : Magnitude := ⟨1005 * 2^52,by decide⟩

theorem fixed_max :
    (sign true big ++ fixedUnits big 100).length = 123 := by
  have len := digits_length_eq decimal (fixedInteger big 100) 121
    (by decide) (by decide) (by decide)
  rw [List.length_append,show (sign true big).length = 1 by decide]
  simp only [fixedUnits,ite_eq_right (show (100 : Nat) ≠ 0 by decide),point_length,List.length_append,
    List.length_replicate,len]

theorem exponential_max :
    (sign true 1 ++ exponentialUnits 1 100).length = 108 := by
  have exp : (parts 1 100).2 = -324 := by
    simp only [parts,ite_eq_right (show (1 : Magnitude) ≠ 0 by decide),significant]
    rw [unique_decade 1 (by decide) 750 (by decide) (by decide)]
    decide
  rw [List.length_append,show (sign true 1).length = 1 by decide]
  change 1 + (scientific (parts 1 100).1 100 (parts 1 100).2).length = _
  rw [exp]
  have digitsLen := digits_length_eq decimal (-324 : Int).natAbs 3
    (by decide) (by decide) (by decide)
  simp only [scientific, ite_eq_right (show (100 : Nat) ≠ 0 by decide),List.length_append,point_length,digitsLen,
    (parts_bounds 1 100).1, List.length_cons, List.length_nil]

theorem precision_max :
    (sign true tiny ++ precisionUnits tiny 100).length = 108 := by
  have exp : (parts tiny 99).2 = -6 := by
    simp only [parts,ite_eq_right (show tiny ≠ 0 by decide),significant]
    rw [unique_decade tiny (by decide) 1068 (by decide) (by decide)]
    decide
  rw [List.length_append,show (sign true tiny).length = 1 by decide]
  have len := (parts_bounds tiny 99).1
  unfold precisionUnits
  simp only [Nat.reduceSub]
  generalize parts tiny 99 = pair at *
  obtain ⟨ds,e⟩ := pair
  dsimp only at *
  subst e
  simp [len]

def exactLength (δ : Dispatch) (h : Heap) (r : Realm) (op : Runtime.NumberAudit.Method)
    (m : Magnitude) :=
  ∃ text, Runs δ h (publicCall r op (.number (.finite true m)) [.number (.ofInt 100)])
      h (.ok (.string text)) ∧ text.val.length = limit op

/-- All three precision-method bounds are attained. The witnesses are
−2^67, −2^(−1074), and −2^(−18) with precision or fraction count 100. -/
theorem sharp (installed : Installed r h) :
    exactLength dispatch h r .fixed big ∧ exactLength dispatch h r .exponential 1 ∧
    exactLength dispatch h r .precision tiny := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨⟨_,Nat.lt_of_le_of_lt (Nat.le_of_eq fixed_max) (by decide)⟩,?_,fixed_max⟩
    apply installed.direct (x := .finite true big) (y := .ofInt 100) (.inl rfl) rfl
    intro start
    change render (signed true big (FixedLayout big 100)) start start _
    exact ⟨rfl,_,⟨_,(fixed_layout_iff ..).mpr rfl,rfl⟩,rfl⟩
  · refine ⟨⟨_,Nat.lt_of_le_of_lt (Nat.le_of_eq exponential_max) (by decide)⟩,?_,exponential_max⟩
    apply installed.direct (x := .finite true 1) (y := .ofInt 100) (.inl rfl) rfl
    intro start
    change render (signed true 1 (ExponentialLayout 1 100)) start start _
    exact ⟨rfl,_,⟨_,(exponential_layout_iff ..).mpr rfl,rfl⟩,rfl⟩
  · refine ⟨⟨_,Nat.lt_of_le_of_lt (Nat.le_of_eq precision_max) (by decide)⟩,?_,precision_max⟩
    apply installed.direct (x := .finite true tiny) (y := .ofInt 100) (.inl rfl) rfl
    intro start
    change render (signed true tiny (PrecisionLayout tiny 100)) start start _
    exact ⟨rfl,_,⟨_,(precision_layout_iff _ _ (by decide) _).mpr rfl,rfl⟩,rfl⟩

end Checks.NumberAudit
