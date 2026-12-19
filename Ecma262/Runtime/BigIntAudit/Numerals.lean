module

public import Ecma262.Runtime.BigIntAudit.Public

@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn err o : ObjectId}
  {op : Method} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv value bits radix : Value} {w : Nat} {z : Int} {base : Radix}


open ReferenceRecords OperatorsAudit ValueDomain
open Prototype (Branded)

variable {n : Number} {x : ValueDomain.Real} {s : JSString}

theorem Width.numeric :
    Width.index δ r (.number n) = Width.indexCheck (Word.integer n) :=
  followed_success _ _

theorem Width.valid (finite : mathematical (.number n) = some x)
    (trunc : x.truncate = (w : Int)) (small : w < 2^53) :
    Width.index δ r (.number n) = success w := by
  rw [numeric,Word.integer,(extended_finite _ _).mpr finite]
  have upper : (w : Int) < 2^53 := by omega
  simp only [trunc,indexCheck,upper,and_true,Int.natCast_nonneg,ite_true,Int.toNat_natCast]

theorem Width.big : Width.integer δ r (.bigint z) = success z :=
  followed_success _ _

theorem Width.rejectNumber : Width.integer δ r (.number n) = ReferenceRecords.failure .typeError :=
  followed_success _ _

theorem Width.string (parse : NumericText.stringToBigInt s = some z) :
    Width.integer δ r (.string s) = success z := by
  rw [integer,show coercion δ (toPrimitive r.options (.string s) .number) =
    success ⟨.string s, by simp [Value.kind]⟩ from rfl,followed_success]
  simp [primitive,parse]

theorem Width.badString (parse : NumericText.stringToBigInt s = none) :
    Width.integer δ r (.string s) = ReferenceRecords.failure .syntaxError := by
  rw [integer,show coercion δ (toPrimitive r.options (.string s) .number) =
    success ⟨.string s, by simp [Value.kind]⟩ from rfl,followed_success]
  simp [primitive,parse]

theorem Prototype.numeric :
    radixEffect δ r (.number n) = baseCheck n := by
  rw [radixEffect,ite_eq_right (by simp)]
  exact followed_success _ _

theorem Prototype.valid (finite : mathematical (.number n) = some x)
    (trunc : x.truncate = (base.val : Int)) :
    radixEffect δ r (.number n) = success base := by
  have fin : n.isFinite = true := by cases n <;> first | rfl | contradiction
  have val := (intForBits_truncate _ _ finite).trans trunc
  have bound := base.property
  rw [numeric,baseCheck,dite_eq_left (by exact ⟨fin,by omega⟩)]
  congr 1
  exact Subtype.ext (by simp [val])

theorem Prototype.invalid
    (bad : ∀ x, mathematical (.number n) = some x → x.truncate < 2 ∨ 36 < x.truncate) :
    radixEffect δ r (.number n) = ReferenceRecords.failure .rangeError := by
  rw [numeric,baseCheck,dite_eq_right]
  rintro ⟨finite,lo,hi⟩
  cases n with
  | nan | inf => contradiction
  | finite s m =>
    have eq := finite_value s m
    have bounds := bad _ eq
    rw [← intForBits_truncate _ _ eq] at bounds
    omega

theorem Installed.truncate (installed : Installed r h) (yes : Branded h recv z)
    (finite : mathematical (.number n) = some x) (trunc : x.truncate = (base.val : Int))
    (valid : Signed z base s) :
    Public (ecmaDispatch caller opts host policy) r h .toString recv (.number n :: args) h
      (.ok (.string s)) := by
  refine installed.render yes (fun _ => ?_) rfl valid
  rw [show argument (.number n :: args) 0 = .number n from rfl,Prototype.valid finite trunc]
  exact ⟨rfl,rfl⟩

theorem Installed.invalid (installed : Installed r h) (yes : Branded h recv z)
    (bad : ∀ x, mathematical (.number n) = some x → x.truncate < 2 ∨ 36 < x.truncate)
    (fresh : h.objects err = none) :
    Public (ecmaDispatch caller opts host policy) r h .toString recv (.number n :: args)
      (h.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) := by
  refine installed.fault fresh (fun fn => ?_) rfl
  apply Prototype.abrupt.mpr
  refine .inr ⟨z,Branded.entered yes,?_⟩
  rw [show argument (.number n :: args) 0 = .number n from rfl,Prototype.invalid bad]
  exact ⟨rfl,rfl⟩

theorem Installed.slice (installed : Installed r h) (signed : Bool)
    (finite : mathematical (.number n) = some x)
    (trunc : x.truncate = (w : Int)) (small : w < 2^53) :
    Public (ecmaDispatch caller opts host policy) r h (Width.method signed) recv
      (.number n :: .bigint z :: args) h (.ok (.bigint (Width.cut signed w z))) := by
  refine installed.width (mid := h) signed (fun _ => ?_) (fun _ => ?_) rfl
    ((Width.cut_iff signed w z _).mp rfl)
  · rw [show argument (.number n :: .bigint z :: args) 0 = .number n from rfl,
      Width.valid finite trunc small]
    exact ⟨rfl,rfl⟩
  · rw [show argument (.number n :: .bigint z :: args) 1 = .bigint z from rfl,Width.big]
    exact ⟨rfl,rfl⟩

end Ecma262.Runtime.BigIntAudit
