module

public import Ecma262.Runtime.RegExpMatchAudit.Global

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit
open ReferenceRecords RegExpReplaceAudit
open RegExpSymbolFn (fullUnicode)
open DestructuringAudit.Fresh (array_index data lastValue)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 750000

variable {δ : Dispatch} {r : Realm} {obj array : ObjectId} {s flags : JSString}
  {h mid f : Heap} {texts : List JSString} {c : Cell} {v : Value} {err : Abrupt}

/-- All actual array indices reflect the text obtained on the
corresponding iteration. In particular a large counter rounded by 𝔽
cannot alias any of these indices. -/
theorem ResultArray.indexed (info : ResultArray r texts c) {k : Key} {j : Nat}
    (index : Ordinary.arrayIndex k = some j) :
    c.base.own k = texts[j]?.map (fun text => data (.string text)) := by
  obtain ⟨writes,render,fields⟩ := info.fields
  rw [fields k (ArrayInstances.not_length index)]
  have atKey {i : Nat} {name : JSString} {value : Value}
      (atI : writes[i]? = some (name,value)) :
      (.str name : Key) = k ↔ i = j := by
    have format := (render.entry atI).1
    rw [Nat.zero_add] at format
    constructor
    · rintro rfl; exact ((array_index format).mp index).1
    · rintro rfl
      let choice : NumericText.Choice := fun _ _ => false
      have idx := (Index.fast_path choice _ _).mp index
      have matchIndex := (array_index format).mpr ⟨rfl,by have := idx.2; omega⟩
      exact Index.integer_unique_key ((Index.fast_path choice _ _).mp matchIndex).1 idx.1
  unfold lastValue
  cases found : writes.reverse.find? (fun p => Key.str p.1 == k) with
  | some pair =>
    obtain ⟨name,value⟩ := pair
    have here := List.find?_some found
    have eq : Key.str name = k := beq_iff_eq.mp here
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
    rw [← (atKey atI).mp eq]
    have item := (render.entry atI).2
    cases text : texts[i]? with
    | none => rw [text] at item; contradiction
    | some t =>
      simp only [text,Option.map_some,Option.some.injEq] at item
      subst value; rfl
  | none =>
    have absent : texts.length ≤ j := by
      apply Nat.le_of_not_gt
      intro present
      rw [←render.length] at present
      have presentAt : ∃ pair, writes[j]? = some pair := ⟨writes[j], List.getElem?_eq_getElem present⟩
      obtain ⟨pair,atJ⟩ := presentAt
      obtain ⟨name,value⟩ := pair
      exact List.find?_eq_none.mp found _
        (List.mem_reverse.mpr (List.mem_iff_getElem?.mpr ⟨_,atJ⟩)) (beq_iff_eq.mpr ((atKey atJ).mpr rfl))
    rw [List.getElem?_eq_none absent]; rfl

/-- Exactly one execution, returning whatever object or null it yields. -/
theorem non_global (no : 103 ∉ flags.val) :
    collect δ r obj s flags h f (.ok v) ↔
      ∃ result, execute δ r obj s h f (.ok result) ∧ v = protoValue result := by
  rw [collect,ite_eq_right (mt (global_flags flags).mp no),followed_ok]
  constructor
  · rintro ⟨_,_,ex,rfl,ok⟩
    exact ⟨_,ex,Except.ok.inj ok⟩
  · rintro ⟨_,ex,rfl⟩
    exact ⟨_,_,ex,rfl,rfl⟩

theorem global_ok (yes : 103 ∈ flags.val) :
    collect δ r obj s flags h f (.ok v) ↔
      ∃ reset array texts last,
        writeIndex δ obj .zero h reset (.ok ()) ∧ reset.objects array = none ∧
        Prefix δ r obj s (fullUnicode flags) array 0
          (reset.set array (ArrayInstances.initial r 0)) last texts ∧
        execute δ r obj s last f (.ok none) ∧ v = answer array texts.length := by
  rw [collect,ite_eq_left ((global_flags flags).mpr yes)]
  simp only [followed_ok,emptyArray,loop_ok,Nat.zero_add]
  constructor
  · rintro ⟨_,_,write,_,_,⟨_,free,rfl,eq⟩,_,_,hits,last,ret⟩
    cases eq
    exact ⟨_,_,_,_,write,free,hits,last,ret⟩
  · rintro ⟨_,_,_,_,write,free,hits,last,ret⟩
    exact ⟨_,_,write,_,_,⟨_,free,rfl,rfl⟩,_,_,hits,last,ret⟩

theorem global_error (yes : 103 ∈ flags.val) :
    collect δ r obj s flags h f (.error err) ↔
      writeIndex δ obj .zero h f (.error err) ∨
      ∃ reset array texts last,
        writeIndex δ obj .zero h reset (.ok ()) ∧ reset.objects array = none ∧
        Prefix δ r obj s (fullUnicode flags) array 0
          (reset.set array (ArrayInstances.initial r 0)) last texts ∧
        failed δ r obj s (fullUnicode flags) array texts.length last f err := by
  rw [collect,ite_eq_left ((global_flags flags).mpr yes)]
  simp only [followed_error,emptyArray,loop_error,Nat.zero_add]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,_,write,⟨_,_,_,eq⟩|⟨_,_,⟨_,free,rfl,eq⟩,_,_,hits,bad⟩⟩
    · cases eq
    · cases eq
      exact ⟨_,_,_,_,write,free,hits,bad⟩
  · rintro ⟨_,_,_,_,write,free,hits,bad⟩
    exact ⟨_,_,write,.inr ⟨_,_,⟨_,free,rfl,rfl⟩,_,_,hits,bad⟩⟩

end Ecma262.Runtime.RegExpMatchAudit
