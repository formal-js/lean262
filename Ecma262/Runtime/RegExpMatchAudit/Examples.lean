module

public import Ecma262.Runtime.RegExpMatchAudit.Stack

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit.Stack
open ReferenceRecords RegExpReplaceAudit WeakConstructors
open StandardConstructors.Generic (readOwn)
open RegExpInstances (index)
open DestructuringAudit.Fresh (data)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 330000

variable {h : Heap} {r : Realm} {obj pop fn err result array : ObjectId}
  {v : Value} {flags : JSString} {c : Cell}

def resetHeap (h : Heap) (obj pop : ObjectId) (flags : JSString) (v : Value) :=
  h.set obj (fresh pop flags v)
def firstHeap (h : Heap) (obj pop : ObjectId) (flags : JSString) (v : Value) :=
  popped (resetHeap h obj pop flags v) obj (fresh pop flags v) (key "1") 1

theorem reset (live : h.objects obj = some (stack pop flags v)) (r : Realm) :
    writeIndex (ecmaDispatch r) obj .zero h (resetHeap h obj pop flags v) (.ok ()) :=
  assign_ok (old := .number .negZero) live rfl rfl rfl _ r

theorem zeroed (entry : Pop r h pop) (ne : pop ≠ obj) :
    Pop r (resetHeap h obj pop flags v) pop := entry.after (Heap.get_other _ _ _ _ ne)

theorem getIndex {old : Value} {w : Bool} (live : h.objects obj = some c)
    (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (own : c.base.own (key "lastIndex") = some (index old w)) (r : Realm) :
    readKey (ecmaDispatch r) obj (key "lastIndex") h h (.ok old) :=
  Conventions.method_iff.mp (readOwn live kind plain own)

theorem getFlags (live : h.objects obj = some (stack pop flags v)) (r : Realm) :
    readFlags (ecmaDispatch r) r obj h h (.ok flags) := by
  have read : Runs (ecmaDispatch r) h (get obj (key "flags")) h (.ok (.string flags)) :=
    readOwn (w := true) (e := true) (config := true) live rfl rfl rfl
  exact .inl ⟨_,_,Conventions.method_iff.mp read,rfl,rfl⟩

/-- A non-global call reads neither "0" nor "lastIndex" from this
receiver. A borrowed pop consumes one element and returns its identity. -/
theorem non_global (method : MatchEntry r h fn) (entry : Pop r h pop)
    (field : Field r h (.sym r.matchSymbol) fn) (s : JSString)
    (live : h.objects obj = some (stack pop JSString.empty (.object result))) :
    Runs (ecmaDispatch r) h (publicCall r (.sym r.matchSymbol) (.object obj) [.string s])
      (popped h obj (stack pop JSString.empty (.object result)) (key "1") 1)
      (.ok (.object result)) := by
  let a := enter h r fn
  let t := stack pop JSString.empty (.object result)
  have top : Top t pop 1 (key "1") (.object result) :=
    ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,ArrayCallbacks.Sparse.keyOne⟩
  have call : execute (ecmaDispatch r) r obj s a (popped a obj t (key "1") 1)
      (.ok (some result)) := top.execute (entry.after (final := a) rfl) live s ⟨rfl,rfl⟩
  apply (public_match method field).mpr
  refine ⟨popped a obj t (key "1") 1,?_,rfl⟩
  exact .inl ⟨a,s,⟨rfl,rfl⟩,.inl ⟨_,_,getFlags (h := a) live r,.inl ⟨_,_,call,rfl,rfl⟩⟩⟩

/-- A successful search restores the saved negative zero while keeping
the deletion and length mutation made by exec. The index is not cast. -/
theorem search_restores (method : SearchEntry r h fn) (entry : Pop r h pop)
    (field : Field r h (.sym r.searchSymbol) fn) (ne : pop ≠ obj) (diff : result ≠ obj)
    (live : h.objects obj = some (stack pop flags (.object result)))
    (resultLive : h.objects result = some c) (kind : c.flavor = .ordinary)
    (plain : c.typedArray = none) (atIndex : c.base.own (key "index") = some (data v))
    (s : JSString) :
    let t := withIndex (once pop flags (.object result)) (.number .negZero)
    let f := { (firstHeap (enter h r fn) obj pop flags (.object result)).set obj t with contexts := h.contexts }
    Runs (ecmaDispatch r) h (publicCall r (.sym r.searchSymbol) (.object obj) [.string s])
      f (.ok v) ∧
    f.objects obj = some t ∧ t.base.own (key "lastIndex") = some (index (.number .negZero) true) ∧
    t.base.own (key "1") = none ∧ t.base.own lengthKey = some (ArrayInstances.lengthProp 1 true) := by
  intro t f
  refine ⟨?_,Heap.get_set (firstHeap (enter h r fn) obj pop flags (.object result)) obj t,rfl,rfl,rfl⟩
  let a := enter h r fn
  let b := resetHeap a obj pop flags (.object result)
  let g := firstHeap a obj pop flags (.object result)
  let endHeap := g.set obj t
  have read := getIndex (h := a) (old := .number .negZero) (w := true) live rfl rfl rfl r
  have write : adjust (ecmaDispatch r) obj (.number .negZero) (.number .zero)
      a b (.ok ()) := reset (h := a) live r
  have ex : execute (ecmaDispatch r) r obj s b g (.ok (some result)) :=
    (first pop flags (.object result)).execute (h := b) (obj := obj)
      (zeroed (flags := flags) (v := .object result) (entry.after (final := a) rfl) ne)
      (Heap.get_set a obj (fresh pop flags (.object result))) s ⟨rfl,rfl⟩
  have after : g.objects obj = some (once pop flags (.object result)) := Heap.get_set ..
  have current := getIndex (old := .number .zero) (w := true) after rfl rfl rfl r
  have restore : adjust (ecmaDispatch r) obj (.number .zero) (.number .negZero)
      g endHeap (.ok ()) := assign_ok (old := .number .zero) after rfl rfl rfl _ r
  have resultAt : endHeap.objects result = some c := by
    simp only [endHeap,g,firstHeap,resetHeap,popped,Heap.get_other _ _ _ _ diff]
    exact resultLive
  have access : Runs (ecmaDispatch r) endHeap (get result (key "index")) endHeap (.ok v) :=
    readOwn resultAt kind plain atIndex
  apply (public_search method field).mpr
  exact ⟨endHeap,.inl ⟨a,s,⟨rfl,rfl⟩,.inl ⟨_,_,read,
    probe_ok.mpr ⟨_,_,_,_,_,_,write,ex,current,restore,Conventions.method_iff.mp access⟩⟩⟩,rfl⟩

/-- A primitive from exec throws before the second lastIndex read.
Unlike the success case, the positive zero remains in the heap. -/
theorem search_abrupt (method : SearchEntry r h fn) (entry : Pop r h pop)
    (field : Field r h (.sym r.searchSymbol) fn) (ne : pop ≠ obj)
    (live : h.objects obj = some (stack pop flags (.boolean false)))
    (free : h.objects err = none) (s : JSString) :
    let t := once pop flags (.boolean false)
    let f := { (firstHeap (enter h r fn) obj pop flags (.boolean false)).set err
      (errorCell (r.errorProto (.native .typeError))) with contexts := h.contexts }
    Runs (ecmaDispatch r) h (publicCall r (.sym r.searchSymbol) (.object obj) [.string s])
      f (.error (.thrown (.object err))) ∧
    f.objects obj = some t ∧ t.base.own (key "lastIndex") = some (index (.number .zero) true) ∧
    t.base.own (key "1") = none ∧ t.base.own lengthKey = some (ArrayInstances.lengthProp 1 true) := by
  intro t f
  have distinct : err ≠ obj := by rintro rfl; rw [live] at free; contradiction
  refine ⟨?_,(Heap.get_other (firstHeap (enter h r fn) obj pop flags (.boolean false)) err obj
    (errorCell (r.errorProto (.native .typeError))) distinct.symm).trans (Heap.get_set ..),rfl,rfl,rfl⟩
  let a := enter h r fn
  let b := resetHeap a obj pop flags (.boolean false)
  let g := firstHeap a obj pop flags (.boolean false)
  have read := getIndex (h := a) (old := .number .negZero) (w := true) live rfl rfl rfl r
  have write : adjust (ecmaDispatch r) obj (.number .negZero) (.number .zero)
      a b (.ok ()) := reset (h := a) live r
  have ex : execute (ecmaDispatch r) r obj s b g (.error (.fault .typeError)) :=
    (first pop flags (.boolean false)).execute (h := b) (obj := obj)
      (zeroed (flags := flags) (v := .boolean false) (entry.after (final := a) rfl) ne)
      (Heap.get_set a obj (fresh pop flags (.boolean false))) s ⟨rfl,rfl⟩
  have space : g.objects err = none := by
    simp only [g,firstHeap,resetHeap,popped,Heap.get_other _ _ _ _ distinct]
    exact free
  apply (public_search method field).mpr
  exact ⟨g,g.set err (errorCell (r.errorProto (.native .typeError))),.fault .typeError,
    .inl ⟨a,s,⟨rfl,rfl⟩,.inl ⟨_,_,read,probe_error.mpr (.inr ⟨_,write,.inl ex⟩)⟩⟩,
    ⟨_,space,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.RegExpMatchAudit.Stack
