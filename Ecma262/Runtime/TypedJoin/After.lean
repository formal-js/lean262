module

public import Ecma262.Runtime.TypedJoin.Invalid

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

open ArrayJoin (Trace visit delimiter field)
variable {b' : BufferSlots} {methodName : Option Key}
    {parts : List JSString} {err : Option Abrupt} {text first : JSString}

theorem Current.checked (now : Current h o v b) (ok : Fits (sample o v b)) :
    TypedIndex.validate δ (.object o) h h (.ok (sample o v b)) := by
  rw [now.validate,fits.mpr ok]
  exact ⟨rfl,rfl⟩

/-- A local shrink can remove just the suffix of a tracking view.
It removes the whole view if even one element of a fixed view no
longer fits. Detachment also removes the whole view. -/
theorem Current.suffix (now : Current h o v b) (safe : i+n ≤ 2^53)
    (lost : (sample o v b).outOfBounds = true ∨ (sample o v b).length ≤ i) :
    Trace (visit dispatch r o methodName args) i n h z parts err ↔
      z = h ∧ parts = List.replicate n JSString.empty ∧ err = none := by
  obtain ⟨_,found,plain,slot⟩ := now.obj
  apply empty_suffix found plain slot safe
  intro j lo hi
  exact (now.lost (by omega)).mpr (lost.imp_right fun le => Nat.le_trans le lo)

theorem separators (text : JSString) (n : Nat) (first : JSString) :
    List.intercalate text.val ((first :: List.replicate n JSString.empty).map Subtype.val) =
      first.val ++ (List.replicate n text.val).flatten := by
  induction n generalizing first with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.map_cons,List.map_cons,List.intercalate_cons_cons]
    specialize ih JSString.empty
    rw [List.map_cons] at ih
    rw [ih,List.replicate_succ,List.flatten_cons,List.append_assoc]
    rfl

/-- A post-conversion invalidation leaves exactly the separators.
The original length controls their count, including the empty case. -/
theorem after_separator (before : Current h o v b) (ok : Fits (sample o v b))
    (small : (sample o v b).length < 2^53)
    (convert : delimiter dispatch r sep h mid (.ok text))
    (after : Current mid o v b')
    (lost : (sample o v b').outOfBounds = true ∨ (sample o v b').length = 0)
    (fit : ((sample o v b).length-1) * text.val.length < 2^53) :
    ∃ s : JSString, s.val = (List.replicate ((sample o v b).length-1) text.val).flatten ∧
      Runs dispatch h (TypedFn.join r (.object o) sep) mid (.ok (.string s)) := by
  have bounded : (List.replicate ((sample o v b).length-1) text.val).flatten.length < 2^53 := by
    simpa [List.length_flatten,List.sum_replicate_nat] using fit
  let s : JSString := ⟨_,bounded⟩
  refine ⟨s,rfl,joined.mpr ⟨_,_,_,_,List.replicate (sample o v b).length JSString.empty,
    before.checked ok,convert,?_,s,?_,rfl⟩⟩
  · exact (after.suffix (i := 0) (n := (sample o v b).length) (by omega)
      (lost.imp_right fun eq => Nat.le_of_eq eq)).mpr ⟨rfl,rfl,rfl⟩
  · change (List.replicate ((sample o v b).length-1) text.val).flatten = _
    cases (sample o v b).length with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ (n := n) (a := JSString.empty),separators]
      rfl

/-- Only the first element reaches the locale method if the view is
invalidated there. The call uses the original element as this, and its
result is stringified in the post-call heap. -/
theorem after_callback {got called : Heap} {element answer : Value}
    (before : Current h o v b) (ok : Fits (sample o v b))
    (count : (sample o v b).length = n+1) (small : n+1 < 2^53)
    (read : TypedIndex.getElement dispatch o (.ofInt 0) h got (.ok element))
    (usable : element ≠ .undefined ∧ element ≠ .null)
    (invoke : ArrayJoin.invoked dispatch r element (key "toLocaleString") [] got called (.ok answer))
    (coerce : SubstitutionAudit.str dispatch r answer called mid (.ok first))
    (after : Current mid o v b')
    (lost : (sample o v b').outOfBounds = true ∨ (sample o v b').length ≤ 1)
    (fit : first.val.length + n * r.localizedListSeparator.val.length < 2^53) :
    ∃ s : JSString, s.val = first.val ++ (List.replicate n r.localizedListSeparator.val).flatten ∧
      Runs dispatch h (TypedFn.toLocaleString r (.object o)) mid (.ok (.string s)) := by
  have bounded : (first.val ++ (List.replicate n r.localizedListSeparator.val).flatten).length < 2^53 := by
    simpa [List.length_flatten,List.sum_replicate_nat] using fit
  let s : JSString := ⟨_,bounded⟩
  have head : visit dispatch r o (some (key "toLocaleString")) [] 0 h mid (.ok first) := by
    obtain ⟨_,found,plain,slot⟩ := before.obj
    rw [TypedJoin.element found plain slot (by decide)]
    refine .inl ⟨_,_,read,?_⟩
    rw [field,ite_eq_left usable]
    exact .inl ⟨_,_,invoke,coerce⟩
  refine ⟨s,rfl,localized.mpr ⟨_,_,before.checked ok,first :: List.replicate n JSString.empty,?_,
    s,(separators _ _ _).symm,rfl⟩⟩
  rw [count]
  exact .next head ((after.suffix (by omega) lost).mpr ⟨rfl,rfl,rfl⟩)

end Ecma262.Runtime.TypedJoin
