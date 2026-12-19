module

public import Ecma262.Runtime.TypedIndex.Validation
public import Ecma262.Runtime.TypedPublic
public import Ecma262.Runtime.PromiseAudit.Species
public import Ecma262.Runtime.ArrayMoves.Arithmetic
public import Ecma262.ValueDomain.Numeric

@[expose] public section

namespace Ecma262.Runtime.TypedCopy
open ReferenceRecords TypedIndex
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {obj src ctor : ObjectId}
    {args : List Value} {size n : Nat}

/-- A singleton Number requests a lower bound. The buffer constructor
forms have no such test, even when their final argument is a Number. -/
def tooShort (size : Nat) : List Value → Bool
  | [.number x] => numericLess (.bigint size) (.number x) == some true
  | _ => false

theorem exact_test (small : n ≤ 2^53) :
    tooShort size [.number (.ofInt n)] = true ↔ size < n := by
  obtain ⟨m,repr⟩ := Index.representable n small
  rw [tooShort,Index.exact_integer repr,numericLess,beq_iff_eq,Option.some.injEq,
    decide_eq_true_eq,Number.signed,repr]
  simp only [Bool.false_eq_true,ite_false,Int.natCast_mul]
  have pos : (0 : Int) < Number.scale := by decide
  constructor
  · intro less
    exact Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_right less (Int.le_of_lt pos))
  · intro less
    exact Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr less) pos


def checked (δ : Dispatch) (args : List Value) (obj : ObjectId) : Effect ObjectId :=
  followed (run δ (validateTypedArray (.object obj) .sc)) fun w =>
    if tooShort w.length args then failure .typeError else success obj

def constructView (δ : Dispatch) (ctor : ObjectId) (args : List Value) : Effect ObjectId :=
  followed (method δ ctor (.construct args ctor)) (checked δ args)

theorem run_construct : run δ (typedArrayCreateFromConstructor ctor args) =
    constructView δ ctor args := by
  simp only [typedArrayCreateFromConstructor,constructView,construct,Bind.bind,run_bind,run_invoke,
    Option.getD_none]
  apply congrArg (followed _)
  funext o
  rw [checked]
  apply congrArg (followed _)
  funext w
  rcases args with _|⟨v,_|⟨y,ys⟩⟩
  · exact run_done _
  · cases v <;> try exact run_done _
    simp only [tooShort,run_if,run_raise,pure,run_done]
    rfl
  · cases v <;> exact run_done _

def species (δ : Dispatch) (r : Realm) (obj : ObjectId) (args : List Value) : Effect ObjectId :=
  followed (slots obj) fun original =>
  followed (PromiseAudit.species δ r obj (r.typedConstructor original.element)) fun ctor =>
  followed (constructView δ ctor args) fun result =>
  followed (slots result) fun dest =>
    if dest.element.big == original.element.big then success result else failure .typeError

def sameType (δ : Dispatch) (r : Realm) (obj : ObjectId) (length : Nat) : Effect ObjectId :=
  followed (slots obj) fun original =>
    constructView δ (r.typedConstructor original.element) [.number (.ofInt length)]

theorem run_sameType :
    run δ (typedArrayCreateSameType r obj n) = sameType δ r obj n := by
  simp only [typedArrayCreateSameType,sameType,Bind.bind,run_bind,run_slots,run_construct]

theorem run_species :
    run δ (typedArraySpeciesCreate r obj args) = species δ r obj args := by
  simp only [typedArraySpeciesCreate,species,Bind.bind,run_bind,run_slots,run_construct,
    PromiseAudit.run_species,pure,run_if,run_raise,run_done]

end Ecma262.Runtime.TypedCopy
