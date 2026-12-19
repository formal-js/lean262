module

public import Ecma262.Runtime.ArraySplice.Dense

@[expose] public section

namespace Ecma262.Runtime.ArraySplice
open ReferenceRecords
open ArrayMoves (rendered update_ok)
set_option exponentiation.threshold 2200
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {form : Form}
  {h z : Heap} {fn o a : ObjectId} {recv : Value} {args : List Value}
  {n start del i j : Nat} {items : List Value}

/-- HasProperty is on the source including inherited properties. Its
false result ends this iteration in the post-Has heap, without writing
or deleting anything on the species object. -/
theorem sparse :
    act δ (.sparse o a i j) h z (.ok ()) ↔
      ∃ s, Number.ToString (.ofInt i) decimal s ∧
        (method δ o (.has (.str s)) h z (.ok false) ∨
        ∃ m t v d, method δ o (.has (.str s)) h m (.ok true) ∧
          method δ o (.get (.str s) (.object o)) m t (.ok v) ∧
          Number.ToString (.ofInt j) decimal d ∧
          method δ a (.defineOwn (.str d) (dataDescriptor v)) t z (.ok true)) := by
  rw [act,rendered]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [followed_ok]
  constructor
  · rintro ⟨m,(_|_),has,rest⟩
    · obtain ⟨rfl,_⟩ := rest; exact .inl has
    · simp only [ite_true,followed_ok] at rest
      obtain ⟨t,v,get,mid,key,⟨rfl,d,fmt,eq⟩,put⟩ := rest
      cases eq
      exact .inr ⟨m,mid,v,d,has,get,fmt,update_ok.mp put⟩
  · rintro (no|⟨m,t,v,d,has,get,fmt,put⟩)
    · exact ⟨_,false,no,rfl,rfl⟩
    · refine ⟨_,true,has,?_⟩
      simp only [ite_true,followed_ok]
      exact ⟨_,_,get,_,_,⟨rfl,d,fmt,rfl⟩,update_ok.mpr put⟩

/-- Throw TypeError before consulting the constructor or attempting
allocation, also when ArrayCreate would otherwise throw RangeError. -/
theorem too_large (large : n+items.length-del ≥ 2^53) :
    edit δ r form o n start del items = failure .typeError := by
  rw [edit,ite_eq_left (by omega)]

theorem array_limit (large : n+items.length-del ≥ 2^32)
    (ok : n+items.length-del < 2^53) :
    edit δ r .toSpliced o n start del items = failure .rangeError := by
  rw [edit,ite_eq_right (by omega),result,ArrayPublic.Species.ordinary,ite_eq_left (by omega),
    followed_failure]

def Form.code : Form → ArrayMethod
  | .splice => .splice
  | .toSpliced => .toSpliced

def Form.label : Form → JSString
  | .splice => lit "splice"
  | .toSpliced => lit "toSpliced"

theorem Form.listed (form : Form) : (form.label,2,form.code) ∈ arrayMethods := by
  cases form <;> decide +kernel

theorem array_eq :
    run δ (arrayMethod r form.code recv args) = operation δ r form recv args := by
  cases form with
  | splice => exact splice_eq
  | toSpliced => exact toSpliced_eq

theorem algorithm :
    run δ (builtinCall r fn (.array form.code) recv args opts) = operation δ r form recv args :=
  array_eq (form := form)

/-- The installed prototype methods, including the real property
lookup and call, publication of native errors, trap side effects and
restoration of the caller. This result does not need a private-result
assumption or a restriction to Array receivers. -/
theorem installed (ins : Flatten.Installed r h) (form : Form) (recv : Value) (args : List Value) :
    ∃ fn, Flatten.Link r h form.label 2 (.array form.code) fn ∧
      ∀ final out, Runs (ecmaDispatch initial opts host policy) h
        (Flatten.publicCall r form.label recv args) final out ↔
        ArrayPublic.observe r fn
          (operation (ecmaDispatch initial opts host policy) r form recv args) h final out :=
  ArrayPublic.all_methods ins form.listed (array_eq (form := form))

end Ecma262.Runtime.ArraySplice
