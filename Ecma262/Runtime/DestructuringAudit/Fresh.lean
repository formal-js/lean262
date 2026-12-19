module

public import Ecma262.Runtime.DestructuringAudit.Fresh.History

@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit.Fresh
open ArrayInstances ReferenceRecords

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {it : IteratorRecord}
    {h start final : Heap} {out : Outcome Result} {c : Cell} {writes : Log}
    {k : Key} {j : Nat}

theorem History.key_at (proof : History δ r o (it,0) h final out writes)
    (idx : Ordinary.arrayIndex k = some j) (written : writes[i]? = some (s,v)) :
    Key.str s = k ↔ i = j := by
  have render : Number.ToString (Number.ofInt i) decimal s := by
    simpa only [Nat.zero_add] using proof.rendered written
  constructor
  · rintro rfl
    exact ((array_index render).mp idx).1
  · rintro rfl
    let choice : NumericText.Choice := fun _ _ => false
    have index := (Index.fast_path choice k i).mp idx
    have valid := (array_index render).mpr ⟨rfl,by have := index.2; omega⟩
    exact Index.integer_unique_key ((Index.fast_path choice _ _).mp valid).1 index.1

/-- All actual array indices still point to the corresponding yielded
element. Repeated large counters never overwrite smaller array indices. -/
theorem History.at_index (proof : History δ r o (it,0) h final out writes)
    (idx : Ordinary.arrayIndex k = some j) :
    lastValue writes k = writes[j]?.map Prod.snd := by
  unfold lastValue
  cases found : writes.reverse.find? (fun p => Key.str p.1 == k) with
  | some pair =>
    obtain ⟨s,v⟩ := pair
    have here := List.find?_some found
    have eq : Key.str s = k := beq_iff_eq.mp here
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    rw [← (proof.key_at idx atI).mp eq,atI]
  | none =>
    cases written : writes[j]? with
    | none => rfl
    | some pair =>
      obtain ⟨s,v⟩ := pair
      have eq := (proof.key_at idx written).mpr rfl
      exact False.elim (List.find?_eq_none.mp found _
        (List.mem_reverse.mpr (List.mem_iff_getElem?.mpr ⟨j,written⟩)) (beq_iff_eq.mpr eq))

/-- Observable state of a newly allocated rest array after collection,
including the partial array left on abrupt iterator completion. -/
structure RestArray (r : Realm) (writes : Log) (b : Cell) : Prop where
  ready : Ready b (min writes.length (2^32 - 1))
  proto : b.base.prototype = some r.arrayProto
  own : ∀ key, key ≠ lengthKey → b.base.own key = (lastValue writes key).map data
  indexed : ∀ key index, Ordinary.arrayIndex key = some index →
    b.base.own key = writes[index]?.map (fun p => data p.2)

theorem History.array (arrays : TemplateAudit.Arrays δ)
    (frame : Unchanged δ r o h (it,0))
    (live : h.objects o = some (ArrayInstances.initial r 0))
    (proof : History δ r o (it,0) h final out writes) :
    ∃ b, final.objects o = some b ∧ RestArray r writes b := by
  obtain ⟨b,found,info⟩ := proof.contents arrays frame .startAt live (ready_new r)
  have own : ∀ k, k ≠ lengthKey → b.base.own k = (lastValue writes k).map data := by
    intro k ne
    obtain ⟨_,_,_,_,_,absent⟩ := initial_properties r none (n := 0) (by decide)
    rw [info.fields k ne,absent k ne]
    cases lastValue writes k <;> rfl
  refine ⟨b,found,⟨?_,info.proto,own,?_⟩⟩
  · simpa only [Nat.zero_add,lengthAfter] using info.ready
  · intro key j idx
    rw [own key (ArrayInstances.not_length idx),proof.at_index idx]
    cases writes[j]? <;> rfl


/-- The raw Gather relation may record definition failures for arbitrary
dispatch tables. Under the standard array implementation and local
iterator noninterference, every run is exactly a history with no such
branch. This includes termination due to an abrupt iterator step. -/
theorem collect_iff (arrays : TemplateAudit.Arrays δ)
    (live : h.objects o = some (ArrayInstances.initial r 0))
    (frame : Unchanged δ r o h (it,0)) :
    Runs δ h (Destructuring.collectRest r it o) final out ↔
      ∃ writes result b, History δ r o (it,0) h final out writes ∧
        out = .ok (it.finish,result) ∧ final.objects o = some b ∧ RestArray r writes b := by
  change run δ _ _ _ _ ↔ _
  rw [run_collect,history_iff arrays frame live (ready_new r)]
  constructor
  · rintro ⟨log,proof⟩
    obtain ⟨_,reply⟩ := proof.reply
    obtain ⟨_,found,valid⟩ := proof.array arrays frame live
    exact ⟨log,_,_,proof,reply,found,valid⟩
  · exact fun ⟨_,_,_,proof,_⟩ => ⟨_,proof⟩

theorem ecma_collect (realm : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy)
    (created : Runs (ecmaDispatch realm opts host policy) start (arrayCreate r 0) h (.ok o))
    (frame : Unchanged (ecmaDispatch realm opts host policy) r o h (it,0)) :
    Runs (ecmaDispatch realm opts host policy) h (Destructuring.collectRest r it o) final out ↔
      ∃ writes result b, History (ecmaDispatch realm opts host policy) r o (it,0) h final out writes ∧
        out = .ok (it.finish,result) ∧ final.objects o = some b ∧ RestArray r writes b := by
  rw [create_iff,ite_eq_left (by decide : 0 < 2^32)] at created
  obtain ⟨_,_,rfl,eq⟩ := created
  cases eq
  exact collect_iff (TemplateAudit.ecma realm opts host policy) (Heap.get_set ..) frame

end Ecma262.Runtime.DestructuringAudit.Fresh
