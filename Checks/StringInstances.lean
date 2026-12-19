import Ecma262.Runtime.StringInstances

namespace Checks.StringInstances

open Ecma262 Ecma262.Runtime Ecma262.Runtime.StringInstances
open Ecma262.Runtime.Invariants (unitProperty unitName)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h : Heap} {r : Realm} {o : ObjectId} {c : Cell} {s : JSString}

/-- An unpaired lead, a surrogate pair, and an unpaired trail. -/
def mixed : JSString := ⟨[0xd812,0xd83d,0xde00,0xde34],by decide⟩


theorem zero : unitName mixed ⟨0,by decide⟩ = key "0" := by
  apply congrArg Key.str
  apply Subtype.ext
  change digits decimal 0 = _
  rw [digits]
  rfl

theorem one : unitName mixed ⟨1,by decide⟩ = key "1" := by
  apply congrArg Key.str
  apply Subtype.ext
  change digits decimal 1 = _
  rw [digits]
  rfl

theorem two : unitName mixed ⟨2,by decide⟩ = key "2" := by
  apply congrArg Key.str
  apply Subtype.ext
  change digits decimal 2 = _
  rw [digits]
  rfl

theorem three : unitName mixed ⟨3,by decide⟩ = key "3" := by
  apply congrArg Key.str
  apply Subtype.ext
  change digits decimal 3 = _
  rw [digits]
  rfl

theorem indices : virtualKeys mixed = [key "0",key "1",key "2",key "3"] := by
  rw [← zero,← one,← two,← three]
  rfl

example (r : Realm) (opts : ScriptSyntax.Options) (host : Host) (sort : Option Sort.Policy)
    (live : h.objects r.stringConstructor = some c) (installed : Installed r c)
    (fresh : h.objects o = none) :
    let δ := ecmaDispatch r opts host sort
    let after := h.set o (initial mixed (some r.stringProto))
    Runs δ h (construct r.stringConstructor [.string mixed]) after (.ok o) ∧
    Query δ after (invoke o .getProto) (some r.stringProto) ∧
    Query δ after (invoke o (.own lengthKey))
      (some ⟨.data (.number (Number.ofInt 4)) false,false,false⟩) ∧
    Query δ after (invoke o .ownKeys) [key "0",key "1",key "2",key "3",lengthKey] := by
  have shape := shape_initial mixed (some r.stringProto)
  have found := h.get_set o (initial mixed (some r.stringProto))
  have dispatch : UsesString _ _ o _ mixed _ :=
    ecma_string r opts host sort (h.set o (initial mixed (some r.stringProto))) o shape
  have len := own_invocation found dispatch lengthKey
  rw [own_length shape] at len
  have order := keys_invocation found shape dispatch
  rw [initial_keys,indices] at order
  exact ⟨new_string r opts host sort mixed live installed fresh,prototype found dispatch,len,order⟩

example (live : h.objects o = some c) (shape : Shape mixed c)
    (dispatch : UsesString δ h o c mixed r) :
    Query δ h (get o (key "0")) (.string ⟨[0xd812],by decide⟩) ∧
    Query δ h (get o (key "1")) (.string ⟨[0xd83d],by decide⟩) ∧
    Query δ h (get o (key "2")) (.string ⟨[0xde00],by decide⟩) ∧
    Query δ h (get o (key "3")) (.string ⟨[0xde34],by decide⟩) := by
  have atIndex (i : Fin mixed.val.length) :=
    own_data_get live dispatch (own_unit shape i) (.object o)
  rw [← zero,← one,← two,← three]
  exact ⟨atIndex ⟨0,by decide⟩,atIndex ⟨1,by decide⟩,atIndex ⟨2,by decide⟩,atIndex ⟨3,by decide⟩⟩

example (live : h.objects o = some c) (shape : Shape s c)
    (dispatch : UsesString δ h o c s r) (i : Fin s.val.length) (v recv : Value) :
    Query δ h (invoke o (.set lengthKey v recv)) false ∧
    Query δ h (invoke o (.delete lengthKey)) false ∧
    Query δ h (invoke o (.set (unitName s i) v recv)) false ∧
    Query δ h (invoke o (.delete (unitName s i))) false :=
  ⟨own_frozen_set live dispatch (own_length shape) recv v,frozen_delete live dispatch (own_length shape),
    own_frozen_set live dispatch (own_unit shape i) recv v,frozen_delete live dispatch (own_unit shape i)⟩

example (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (i : Fin s.val.length) :
    Query δ h (invoke o (.defineOwn (unitName s i) {enumerable := some false})) false ∧
    Query δ h (invoke o (.defineOwn (unitName s i) {enumerable := some true})) true := by
  constructor
  · have test := define_unit live dispatch i {enumerable := some false}
    simpa [Descriptor.compatible,Descriptor.validate,Descriptor.allowed,unitProperty,Descriptor.merge] using test
  · have test := define_unit live dispatch i {enumerable := some true}
    simpa [Descriptor.compatible,Descriptor.validate,Descriptor.allowed,unitProperty,
      Descriptor.merge,Descriptor.applyFields,Value.sameValue] using test

example (r : Realm) (δ : Dispatch) (h : Heap) (sym : SymbolId) :
    Query δ h (stringGetOwnProperty r mixed (key "-0")) none ∧
    Query δ h (stringGetOwnProperty r mixed (key "01")) none ∧
    Query δ h (stringGetOwnProperty r mixed (key "4")) none ∧
    Query δ h (stringGetOwnProperty r mixed (.sym sym)) none :=
  by
    have none (k : Key) (diff : k ∉ virtualKeys mixed) :
        Query δ h (stringGetOwnProperty r mixed k) Option.none := by
      have result := virtual_query r δ h mixed k
      have miss : locate mixed k = Option.none := by
        cases eq : locate mixed k with
        | none => rfl
        | some i => exact False.elim (diff (virtual_key.mpr ⟨i,locate_some.mp eq⟩))
      rw [virtualOwn,miss] at result
      exact result
    refine ⟨none _ ?_,none _ ?_,none _ ?_,none _ ?_⟩ <;> rw [indices]
    · decide
    · decide
    · decide
    · simp [key]

def augmented : Cell :=
  let base := (initial mixed none).base
  let prop : Property := ⟨.data .undefined true,true,true⟩
  let base := (base.put (.sym ⟨2⟩) prop).put (key "01") prop
  let base := (base.put (key "17") prop).put (key "-0") prop
  let base := (base.put (.sym ⟨1⟩) prop).put (key "4") prop
  {initial mixed none with base}

example : keys mixed augmented =
    [key "0",key "1",key "2",key "3",key "4",key "17",lengthKey,
      key "01",key "-0",.sym ⟨2⟩,.sym ⟨1⟩] := by
  rw [keys,indices]
  have four : Ordinary.arrayIndex (key "4") = some 4 := by
    change (if 4 < 4294967295 ∧ [52] = digits decimal 4 then some 4 else none) = _
    exact ite_eq_left ⟨by decide,by rw [digits]; rfl⟩
  have seventeen : Ordinary.arrayIndex (key "17") = some 17 := by
    change (if 17 < 4294967295 ∧ [49,55] = digits decimal 17 then some 17 else none) = _
    have spell : digits decimal 17 = [49,55] := by
      rw [digits, dite_eq_right (by decide)]
      change digits decimal 1 ++ [55] = _
      rw [digits]
      rfl
    exact ite_eq_left ⟨by decide,spell.symm⟩
  have extra : Ordinary.arrayIndex (key "01") = none := by
    change (if 1 < 4294967295 ∧ [48,49] = digits decimal 1 then some 1 else none) = _
    apply ite_eq_right
    intro ok
    have := ok.2; rw [digits] at this; contradiction
  have neg : Ordinary.arrayIndex (key "-0") = none := by
    change (if 0 < 4294967295 ∧ [45,48] = digits decimal 0 then some 0 else none) = _
    apply ite_eq_right
    intro ok
    have := ok.2; rw [digits] at this; contradiction
  have len : Ordinary.arrayIndex lengthKey = none := by
    change (if 6598236 < 4294967295 ∧ (lit "length").val = digits decimal 6598236
      then some 6598236 else none) = _
    apply ite_eq_right
    intro ok
    have legal := (Index.digit_facts _ _ (NumberFormat.spells_digits 6598236)).1
    rw [← ok.2] at legal
    have := legal 108 (by decide)
    omega
  have stored : augmented.base.order =
      [lengthKey,.sym ⟨2⟩,key "01",key "17",key "-0",.sym ⟨1⟩,key "4"] := by decide
  have sym (i : SymbolId) : Ordinary.arrayIndex (.sym i) = none := rfl
  simp only [Ordinary.ownPropertyKeys,stored,List.filterMap_cons,List.filter_cons,four,seventeen,
    extra,neg,len,sym,List.mergeSort_pair,Option.map_none,Option.map_some,List.filterMap_nil,List.filter_nil,
    Option.isNone_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
  rfl

theorem large_string : ∃ s : JSString, 2^32 ≤ s.val.length := by
  refine ⟨⟨List.replicate (2^32) 0xd800,by rw [List.length_replicate];decide⟩,?_⟩
  change 2^32 ≤ (List.replicate (2^32) (0xd800 : Unit16)).length
  rw [List.length_replicate]; exact Nat.le_refl _

example : ∃ s : JSString, (keys s (initial s none)).Nodup ∧
    ∀ later : List Key, (∀ name, (own s (initial s none) (.str name)).isSome = true →
      Ordinary.arrayIndex (.str name) = none → Key.str name ∈ later) →
    ¬ (virtualKeys s ++ later).Nodup := by
  obtain ⟨s,size⟩ := large_string
  exact ⟨s,keys_unique (shape_initial _ _),overlap (shape_initial _ _) size⟩

end Checks.StringInstances
