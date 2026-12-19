module

public import Ecma262.Runtime.RegExpMatchAudit.Examples

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit.Stack
open ReferenceRecords RegExpReplaceAudit WeakConstructors
open StandardConstructors.Generic (readOwn)
open RegExpInstances (index)
open DestructuringAudit.Fresh (data install ready_new append_iff)
open RegExpSymbolFn (fullUnicode)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 750000

variable {h : Heap} {r : Realm} {obj pop fn result array : ObjectId}
  {flags : JSString} {c : Cell}

def singleton (r : Realm) :=
  install (ArrayInstances.initial r 0) 0 0 (key "0") (.string JSString.empty)

theorem saveEmpty (live : h.objects array = some (ArrayInstances.initial r 0)) :
    DestructuringAudit.appendValue (ecmaDispatch r) array 0 (.string JSString.empty) h
      (h.set array (singleton r)) (.ok ()) := by
  apply (append_iff (TemplateAudit.ecma r {} {} none) live (ready_new r) _ _).mpr
  exact ⟨lit "0",rfl,rfl,rfl⟩

theorem advanceZero (live : h.objects obj = some c)
    (kind : c.flavor = .ordinary) (plain : c.typedArray = none)
    (own : c.base.own (key "lastIndex") = some (index (.number .zero) true))
    (s : JSString) (u : Bool) (r : Realm) :
    advanceIfEmpty (ecmaDispatch r) r obj s u JSString.empty h
      (h.set obj (withIndex c (.number (.ofInt (RegExp.advanceStringIndex s 0 u))))) (.ok ()) := by
  have read : readLength (ecmaDispatch r) r obj (key "lastIndex") h h (.ok 0) :=
    .inl ⟨_,_,getIndex live kind plain own r,.inl ⟨_,.finite 0,⟨rfl,rfl⟩,rfl,rfl⟩⟩
  exact .inl ⟨_,_,read,assign_ok live kind plain own _ _⟩

/-- The first pop yields an object holding an empty match. The second
returns null. The returned array and the receiver's final position are
both observed after the public caller context is restored. -/
theorem global (method : MatchEntry r h fn) (entry : Pop r h pop)
    (field : Field r h (.sym r.matchSymbol) fn) (ne : pop ≠ obj) (diff : result ≠ obj)
    (live : h.objects obj = some (stack pop flags (.object result)))
    (resultLive : h.objects result = some c) (kind : c.flavor = .ordinary)
    (plain : c.typedArray = none) (zero : c.base.own (key "0") = some (data (.string JSString.empty)))
    (g : 103 ∈ flags.val) (free : h.objects array = none) (s : JSString) :
    ∃ f receiver,
      Runs (ecmaDispatch r) h (publicCall r (.sym r.matchSymbol) (.object obj) [.string s])
        f (.ok (.object array)) ∧
      f.objects array = some (singleton r) ∧
      f.objects obj = some receiver ∧
      receiver.base.own (key "lastIndex") =
        some (index (.number (.ofInt (RegExp.advanceStringIndex s 0 (fullUnicode flags)))) true) ∧
      receiver.base.own lengthKey = some (ArrayInstances.lengthProp 0 true) ∧
      receiver.base.own (key "1") = none ∧ receiver.base.own (key "0") = none := by
  let start := enter h r fn
  let a := resetHeap start obj pop flags (.object result)
  let b := a.set array (ArrayInstances.initial r 0)
  let t := fresh pop flags (.object result)
  let p := popped b obj t (key "1") 1
  let q := p.set array (singleton r)
  let value := Value.number (.ofInt (RegExp.advanceStringIndex s 0 (fullUnicode flags)))
  let u := once pop flags (.object result)
  let w := withIndex u value
  let after := q.set obj w
  let finish := popped after obj w (key "0") 0
  have other : array ≠ obj := by rintro rfl; rw [live] at free; contradiction
  have resultOther : result ≠ array := by rintro rfl; rw [resultLive] at free; contradiction
  have popOther : pop ≠ array := by
    obtain ⟨_,on,_⟩ := entry.live
    rintro rfl; rw [on] at free; contradiction
  have avail : a.objects array = none := (Heap.get_other _ _ _ _ other).trans free
  have top : b.objects obj = some t :=
    (Heap.get_other _ _ _ _ other.symm).trans (Heap.get_set ..)
  have fnAt : Pop r b pop := entry.after (by
    simp only [b,a,resetHeap,Heap.get_other _ _ _ _ popOther,Heap.get_other _ _ _ _ ne]; rfl)
  have firstCall : execute (ecmaDispatch r) r obj s b p (.ok (some result)) :=
    (first pop flags (.object result)).execute fnAt top s ⟨rfl,rfl⟩
  have resultAt : p.objects result = some c := by
    simp only [p,popped,b,a,resetHeap,Heap.get_other _ _ _ _ diff,Heap.get_other _ _ _ _ resultOther]
    exact resultLive
  have read : Runs (ecmaDispatch r) p (get result (key "0")) p (.ok (.string JSString.empty)) :=
    readOwn resultAt kind plain zero
  have text : matchText (ecmaDispatch r) r result p p (.ok JSString.empty) :=
    .inl ⟨_,_,Conventions.method_iff.mp read,rfl,rfl⟩
  have atArray : p.objects array = some (ArrayInstances.initial r 0) := by
    simp only [p,popped,Heap.get_other _ _ _ _ other]
    exact Heap.get_set ..
  have atObj : q.objects obj = some u :=
    (Heap.get_other _ _ _ _ other.symm).trans (Heap.get_set ..)
  have advance := advanceZero atObj rfl rfl rfl s (fullUnicode flags) r
  have popAgain : Pop r after pop := fnAt.after (by
    simp only [after,q,p,popped,Heap.get_other _ _ _ _ popOther,Heap.get_other _ _ _ _ ne])
  have endCall : execute (ecmaDispatch r) r obj s after finish (.ok none) :=
    (last pop flags (.object result) value).execute popAgain (Heap.get_set ..) s ⟨rfl,rfl⟩
  have one : hit (ecmaDispatch r) r obj s (fullUnicode flags) array 0 b after JSString.empty :=
    ⟨_,_,_,_,firstCall,text,saveEmpty atArray,advance⟩
  have loop : Loop (step (ecmaDispatch r) r obj s (fullUnicode flags) array) 0 b finish
      (.ok (.object array)) :=
    loop_ok.mpr ⟨after,[_],.cons one .nil,endCall,rfl⟩
  have collect : RegExpMatchAudit.collect (ecmaDispatch r) r obj s flags start finish
      (.ok (.object array)) := by
    rw [RegExpMatchAudit.collect,ite_eq_left (global_flags flags |>.2 g)]
    exact .inl ⟨a,_,reset (h := start) live r,.inl ⟨b,array,⟨_,avail,rfl,rfl⟩,loop⟩⟩
  have saved : finish.objects array = some (singleton r) := by
    simp only [finish,popped,after,Heap.get_other _ _ _ _ other]
    exact Heap.get_set ..
  refine ⟨{finish with contexts := h.contexts},reduced w (key "0") 0,?_,saved,
    Heap.get_set ..,rfl,rfl,rfl,rfl⟩
  apply (public_match method field).mpr
  exact ⟨finish,.inl ⟨start,s,⟨rfl,rfl⟩,.inl ⟨_,_,getFlags (h := start) live r,collect⟩⟩,rfl⟩

end Ecma262.Runtime.RegExpMatchAudit.Stack
