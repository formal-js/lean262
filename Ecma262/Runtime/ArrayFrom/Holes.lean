module

public import Ecma262.Runtime.ArrayFrom.Classify
public import Ecma262.Runtime.ArrayCallbacks.Sparse

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open WeakConstructors (Entry enter)
open StandardConstructors.Generic (sized size asReceiver blank single makeSingle)
open StandardConstructors.Array (Contents length_set)
open ArrayLiteralAudit (extended)

namespace Holes

def after (r : Realm) (h : Heap) (t : ObjectId) (v : Value) :=
  ((h.set t (blank r 1)).set t (single r 1 v)).set t (extended (single r 1 v) 1)

theorem missing (found : h.objects o = some (sized 1 false)) (k : Key)
    (diff : k ≠ lengthKey) :
    Runs (ecmaDispatch r) h (get o k) h (.ok .undefined) := by
  refine .step (.invoke found (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke found (body := .done none) ?_ .done) ?_
  · change some (Program.done ((sized 1 false).base.own k)) = _
    rw [(size 1 false).2.2.2 k diff]
  exact .step (.invoke found (body := .done none) rfl .done) .done

theorem last (r : Realm) (h : Heap) (t : ObjectId) (v : Value) :
    ∃ m, define (ecmaDispatch r) t (key "0") v (h.set t (blank r 1)) m (.ok ()) ∧
      finish (ecmaDispatch r) t 1 m (after r h t v) (.ok (.object t)) ∧
      Contents r.arrayProto 1 [v] (extended (single r 1 v) 1) := by
  obtain ⟨put,state⟩ := makeSingle (caller := r) (opts := {}) (host := {}) (policy := none)
    r h t v (n := 1) (by decide)
  obtain ⟨set,done⟩ := length_set (TemplateAudit.ecma r {} {} none)
    (Heap.get_set (h.set t (blank r 1)) t (single r 1 v)) state 0 (by decide)
  rw [← run_define,← run_finish]
  exact ⟨_,put,Runs.bind_normal (k := fun _ => .done (Value.object t)) set .done,done⟩

theorem copy (found : h.objects o = some (sized 1 false)) (free : h.objects t = none) :
    fromItems (ecmaDispatch r) r .undefined (.object o) .undefined .undefined h
      (after r h t .undefined) (.ok (.object t)) := by
  have read := missing (r := r) found (.sym r.iteratorSymbol) (by simp [lengthKey])
  have method : ArgumentAudit.syncMethod (ecmaDispatch r) r (.object o) h h (.ok none) :=
    .inl ⟨_,o,⟨rfl,rfl⟩,.inl ⟨_,.undefined,Conventions.method_iff.mp read,rfl,rfl⟩⟩
  have receiver : ArrayPublic.receiver (ecmaDispatch r) r (.object o) h h (.ok (o,1)) := by
    rw [← ArrayPublic.run_receiver]
    exact asReceiver found rfl rfl (size 1 false).2.2.1 (by decide) r
  let mid := h.set t (blank r 1)
  have diff : o ≠ t := by rintro rfl; rw [found] at free; contradiction
  have live : mid.objects o = some (sized 1 false) := (Heap.get_other _ _ _ _ diff).trans found
  have get := missing (r := r) live (key "0") (by decide)
  obtain ⟨_,put,last,_⟩ := last r h t .undefined
  refine .inl ⟨_,(),⟨rfl,rfl⟩,.inl ⟨_,none,method,.inl ⟨_,_,receiver,.inl ⟨mid,t,?_,?_⟩⟩⟩⟩
  · exact .inl ⟨_,false,⟨rfl,rfl⟩,t,free,rfl,rfl⟩
  · exact .inl ⟨_,_,⟨rfl,_,rfl,ArrayCallbacks.Sparse.zero⟩,.inl
      ⟨_,.undefined,Conventions.method_iff.mp get,.inl ⟨_,.undefined,⟨rfl,rfl⟩,.inl ⟨_,_,put,last⟩⟩⟩⟩

theorem one (r : Realm) (free : h.objects t = none) (v : Value) :
    ofItems (ecmaDispatch r) r .undefined [v] h (after r h t v) (.ok (.object t)) := by
  obtain ⟨_,put,done,_⟩ := last r h t v
  refine .inl ⟨h.set t (blank r 1),t,.inl ⟨_,false,⟨rfl,rfl⟩,t,free,rfl,rfl⟩,?_⟩
  simp only [arguments,property_exact (i := 0) (by decide)]
  exact .inl ⟨_,_,⟨rfl,_,rfl,ArrayCallbacks.Sparse.zero⟩,.inl ⟨_,_,put,done⟩⟩

/-- A one-hole ordinary source produces an own undefined-valued element.
Array.of(undefined) produces the very same heap at the same fresh address. -/
theorem public_call (ins : Installed r h) (found : h.objects o = some (sized 1 false))
    (free : h.objects t = none) :
    let out := after r h t .undefined
    Runs (ecmaDispatch r) h (publicCall r (lit "from") .undefined [.object o]) out (.ok (.object t)) ∧
    Runs (ecmaDispatch r) h (publicCall r (lit "of") .undefined [.undefined]) out (.ok (.object t)) ∧
    ∃ c, out.objects t = some c ∧ Contents r.arrayProto 1 [.undefined] c := by
  obtain ⟨fn,link⟩ := ins.methods .fromItems
  obtain ⟨g,other⟩ := ins.methods .ofItems
  exact ⟨(ins.fromItems link).mpr ⟨_,copy (h := enter h r fn) found free,rfl⟩,
    (ins.ofItems other).mpr ⟨_,one (h := enter h r g) r free _,rfl⟩,
    _,Heap.get_set ..,(last r h t .undefined).choose_spec.2.2⟩

end Holes
end Ecma262.Runtime.ArrayFrom
