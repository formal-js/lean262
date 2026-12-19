import Ecma262.Runtime.BigIntAudit

namespace Checks.BigIntAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.BigIntAudit Ecma262.ValueDomain
open WeakConstructors (enter)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {fn err o : ObjectId}

theorem wraparound (big : Installed r h) :
    let args := [Value.number (.ofInt 8),.bigint (-129)]
    Public (ecmaDispatch r) r h .asIntN .null args h (.ok (.bigint 127)) ∧
    Public (ecmaDispatch r) r h .asUintN .null [.number (.ofInt 8),.bigint (-1)] h
      (.ok (.bigint 255)) ∧
    Public (ecmaDispatch r) r h .asIntN .null [.number (.ofInt 8),.bigint 128] h
      (.ok (.bigint (-128))) := by
  have real := ofInt_representable 8 (by decide)
  have val : (Real.ofInt 8).truncate = ((8 : Nat) : Int) := by
    rw [← intForBits_truncate _ _ real]; decide +kernel
  exact ⟨big.slice (z := -129) (args := []) true real val (by decide),
    big.slice (z := -1) (args := []) false real val (by decide),
    big.slice (z := 128) (args := []) true real val (by decide)⟩

theorem zeroWidth (big : Installed r h) (signed : Bool) (free : h.objects err = none) :
    let op := Width.method signed
    Public (ecmaDispatch r) r h op .undefined [.undefined,.string (lit " 0x10 ")] h
      (.ok (.bigint 0)) ∧
    Public (ecmaDispatch r) r h op .undefined [.undefined,.string (lit "1.0")]
      (Order.raiseAt r h err .syntaxError) (.error (.thrown (.object err))) ∧
    Public (ecmaDispatch r) r h op .undefined [.undefined,.number .one]
      (Order.raiseAt r h err .typeError) (.error (.thrown (.object err))) := by
  intro op
  have zero : Width.index (ecmaDispatch r) r .undefined = ReferenceRecords.success 0 :=
    ReferenceRecords.followed_success _ _
  refine ⟨?_,?_,?_⟩
  · refine big.width (mid := h) (w := 0) (z := 16) signed (fun _ => ?_) (fun _ => ?_) rfl
      ((Width.cut_iff _ _ _ _).mp rfl)
    · rw [show argument [.undefined,.string (lit " 0x10 ")] 0 = .undefined from rfl,zero]
      exact ⟨rfl,rfl⟩
    · rw [show argument [.undefined,.string (lit " 0x10 ")] 1 = .string (lit " 0x10 ") from rfl,
        Width.string (z := 16) (by decide +kernel)]
      exact ⟨rfl,rfl⟩
  · refine big.fault free (fun method => ?_) rfl
    rw [effect_method,Width.abrupt]
    refine .inr ⟨enter h r method,0,?_,?_⟩
    · rw [show argument [.undefined,.string (lit "1.0")] 0 = .undefined from rfl,zero]
      exact ⟨rfl,rfl⟩
    · rw [show argument [.undefined,.string (lit "1.0")] 1 = .string (lit "1.0") from rfl,
        Width.badString (by decide +kernel)]
      exact ⟨rfl,rfl⟩
  · refine big.fault free (fun method => ?_) rfl
    rw [effect_method,Width.abrupt]
    refine .inr ⟨enter h r method,0,?_,?_⟩
    · rw [show argument [.undefined,.number .one] 0 = .undefined from rfl,zero]
      exact ⟨rfl,rfl⟩
    · rw [show argument [.undefined,.number .one] 1 = .number .one from rfl,Width.rejectNumber]
      exact ⟨rfl,rfl⟩

/-- Binary64 encoding of 16.5. -/
def sixteenAndHalf : Magnitude := ⟨1027 * 2^52 + 2^47,by decide⟩

theorem text (big : Installed r h) (free : h.objects err = none) :
    Public (ecmaDispatch r) r h .toString (.bigint (-255))
      [.number (.finite false sixteenAndHalf)] h (.ok (.string (lit "-ff"))) ∧
    Public (ecmaDispatch r) r h .toString (.bigint 1295)
      [.number (.ofInt 36)] h (.ok (.string (lit "zz"))) ∧
    Public (ecmaDispatch r) r h .toString (.bigint 0) [] h (.ok (.string (lit "0"))) ∧
    Public (ecmaDispatch r) r h .toString (.bigint 11) [.number .nan]
      (Order.raiseAt r h err .rangeError) (.error (.thrown (.object err))) := by
  have hex := finite_value false sixteenAndHalf
  have hi := ofInt_representable 36 (by decide)
  refine ⟨big.truncate (base := ⟨16,by decide⟩) (.inl rfl) hex ?_ ?_,
    big.truncate (base := ⟨36,by decide⟩) (.inl rfl) hi ?_ ?_,big.decimal (.inl rfl) ?_,
    big.invalid (.inl rfl) ?_ free⟩
  · rw [← intForBits_truncate _ _ hex]; decide +kernel
  · apply spelling.mp; change (lit "-ff").val = BigInt.render (-255) _; decide +kernel
  · rw [← intForBits_truncate _ _ hi]; decide +kernel
  · apply spelling.mp; change (lit "zz").val = BigInt.render 1295 _; decide +kernel
  · apply spelling.mp; change (lit "0").val = BigInt.render 0 _; decide +kernel
  · intro _ impossible; contradiction

end Checks.BigIntAudit
