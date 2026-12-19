module

public import Ecma262.Runtime.TypedSet.Overlap
public import Ecma262.Runtime.TypedIndex.Fixed

@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords OperatorsAudit
open TypedIndex (slots slots_at bounds convert valid)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r initial : Realm} {h m f a b : Heap} {dst src obj : ObjectId}
    {offset source value : Value} {n : Extended} {off : Option Nat} {e : Abrupt}
    {c sc : Cell} {view typedSource : TypedArraySlots} {d s : TypedWitness}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem typed_choice (found : h.objects src = some sc) (slot : sc.typedArray = some typedSource) :
    sourceOps δ r dst off (.object src) h f result ↔ typed δ r dst off src h f result := by
  change followed (objectSlot src) _ _ _ _ ↔ _
  constructor
  · rintro (⟨_,cell,⟨_,seen,rfl,eq⟩,rest⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      cases found.symm.trans seen
      simpa only [slot,Option.isSome_some,ite_true] using rest
    · contradiction
  · intro copy
    exact .inl ⟨_,sc,⟨_,found,rfl,rfl⟩,by simpa only [slot,Option.isSome_some,ite_true] using copy⟩

theorem normal_iff :
    algorithm δ r (.object dst) source offset h f (.ok value) ↔ value = .undefined ∧
      ∃ view n off mid,
        slots dst h h (.ok view) ∧
        coercion δ (toIntegerOrInfinity r.options offset) h mid (.ok n) ∧
        start n mid mid (.ok off) ∧
        sourceOps δ r dst off source mid f (.ok ()) := by
  simp only [algorithm,followed_ok]
  constructor
  · rintro ⟨_,v,valid,mid,n,offset,_,off,validOff,_,⟨⟩,ops,rfl,eq⟩
    have first : ∀ {j}, slots dst h j (.ok v) → j = h := by
      intro j evidence
      obtain ⟨_,c,⟨_,_,rfl,eq⟩,used⟩ := followed_ok.mp evidence
      cases eq
      cases test : c.typedArray <;> rw [test] at used <;> exact used.1
    have second : ∀ {j}, start n mid j (.ok off) → j = mid := by
      intro j valid
      cases n with
      | inf sign => cases sign <;> exact valid.1
      | finite z =>
        rw [start] at valid
        by_cases neg : z < 0
        · rw [ite_eq_left neg] at valid; exact valid.1
        · rw [ite_eq_right neg] at valid; exact valid.1
    cases first valid
    cases second validOff
    exact ⟨Except.ok.inj eq,_,_,_,_,valid,offset,validOff,ops⟩
  · rintro ⟨rfl,v,n,off,mid,valid,offset,validOff,copy⟩
    exact ⟨_,v,valid,mid,n,offset,_,off,validOff,_,(),copy,rfl,rfl⟩

theorem from_typed (brand : h.objects dst = some c) (target : c.typedArray = some view)
    (converted : coercion δ (toIntegerOrInfinity r.options offset) h m (.ok n))
    (accepted : start n m m (.ok off))
    (found : m.objects src = some sc) (slot : sc.typedArray = some typedSource)
    (copy : Runs δ m (TypedFn.setFromTypedArray r dst off src) f (.ok ())) :
    algorithm δ r (.object dst) (.object src) offset h f (.ok .undefined) := by
  apply normal_iff.mpr
  refine ⟨rfl,_,_,_,_,(slots_at brand target).mpr ⟨rfl,rfl⟩,converted,accepted,
    (typed_choice found slot).mpr ?_⟩
  rw [←run_typed]
  exact copy

theorem public_success (ins : TypedConstructors.Abstract r h) {recv : Value} {args : List Value}
    {fn : ObjectId} (link : TypedPublic.Link r h (lit "set") 1 (.typedMethod .set) fn)
    (ok : algorithm dispatch r recv (argument args 0) (argument args 1)
      (WeakConstructors.enter h r fn) f (.ok .undefined)) :
    Runs dispatch h (TypedPublic.publicCall r (lit "set") recv args)
      {f with contexts := h.contexts} (.ok .undefined) :=
  (TypedPublic.observed ins link (body args)).mpr ⟨_,ok,rfl⟩

theorem public_fault (ins : TypedConstructors.Abstract r h) {recv : Value} {args : List Value}
    {fn err : ObjectId} {fault : Fault}
    (link : TypedPublic.Link r h (lit "set") 1 (.typedMethod .set) fn)
    (fail : algorithm dispatch r recv (argument args 0) (argument args 1)
      (WeakConstructors.enter h r fn) f (.error (.fault fault)))
    (fresh : f.objects err = none) :
    Runs dispatch h (TypedPublic.publicCall r (lit "set") recv args)
      {f.set err (errorCell (r.errorProto (.native fault))) with contexts := h.contexts}
      (.error (.thrown (.object err))) :=
  (TypedPublic.observed ins link (body args)).mpr
    ⟨_,_,_,fail,⟨err,fresh,rfl,rfl⟩,rfl⟩

/-- A negative offset bypasses bounds validation and any source access. -/
theorem negative (brand : h.objects dst = some c) (target : c.typedArray = some view)
    (converted : coercion δ (toIntegerOrInfinity r.options offset) h m (.ok n))
    (below : n = .inf true ∨ ∃ z : Int, n = .finite z ∧ z < 0) :
    algorithm δ r (.object dst) source offset h m (.error (.fault .rangeError)) := by
  refine .inl ⟨h,view,(slots_at brand target).mpr ⟨rfl,rfl⟩,
    .inl ⟨m,n,converted,.inr ⟨_,?_,rfl⟩⟩⟩
  rcases below with rfl|⟨z,rfl,neg⟩
  · exact ⟨rfl,rfl⟩
  · rw [start,ite_eq_left neg]; exact ⟨rfl,rfl⟩

/-- A throwing length getter takes precedence over +∞. -/
theorem length_before_infinity (target : bounds δ dst h a (.ok d))
    (boxed : objectFor r source a b (.ok obj))
    (bad : RegExpReplaceAudit.readLength δ r obj lengthKey b f (.error e)) :
    Runs δ h (TypedFn.setFromArrayLike r dst none source) f (.error e) := by
  change run _ _ _ _ _
  rw [run_arrayLike]
  exact .inl ⟨_,_,target,.inl ⟨_,_,boxed,.inr ⟨_,bad,rfl⟩⟩⟩

theorem extent_before_content (target : bounds δ dst h m (.ok d))
    (source : bounds δ src m f (.ok s))
    (outside : off = none ∨ ∃ i, off = some i ∧ d.length < s.length+i) :
    Runs δ h (TypedFn.setFromTypedArray r dst off src) f (.error (.fault .rangeError)) := by
  change run _ _ _ _ _
  rw [run_typed]
  refine .inl ⟨_,_,target,.inl ⟨_,_,source,.inr ⟨_,?_,rfl⟩⟩⟩
  rcases outside with rfl|⟨i,rfl,past⟩
  · exact ⟨rfl,rfl⟩
  · rw [extent,ite_eq_left past]; exact ⟨rfl,rfl⟩

theorem content_before_copy {i : Nat} (target : bounds δ dst h m (.ok d))
    (source : bounds δ src m f (.ok s)) (fits : s.length+i ≤ d.length)
    (mismatch : s.view.element.big ≠ d.view.element.big) :
    Runs δ h (TypedFn.setFromTypedArray r dst (some i) src) f (.error (.fault .typeError)) := by
  change run _ _ _ _ _
  rw [run_typed]
  refine .inl ⟨_,_,target,.inl ⟨_,_,source,
    .inl ⟨f,i,extent_iff.mpr ⟨rfl,fits,rfl⟩,?_⟩⟩⟩
  rw [copyTo,ite_eq_left mismatch]
  exact ⟨rfl,rfl⟩

theorem conversion_then_skip {num : Numeric} {x : Number}
    (brand : h.objects dst = some c) (target : c.typedArray = some view)
    (conversion : convert δ r view.element value h m (.ok num))
    (invalid : valid δ dst x m f (.ok false)) :
    writeElement δ r dst x value h f (.ok ()) :=
  .inl ⟨_,_,(slots_at brand target).mpr ⟨rfl,rfl⟩,
    .inl ⟨_,_,conversion,.inl ⟨_,_,invalid,rfl,rfl⟩⟩⟩

end Ecma262.Runtime.TypedSet
