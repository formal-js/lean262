module

public import Ecma262.Runtime.StringIterators.Step

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringIterators
open ContainerIterators RealmStages StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def complete (r : Realm) : Program Unit := do
  let iter ← createBuiltinFunction r .stringIter 0 (key "[Symbol.iterator]")
  installData r.stringProto (.sym r.iteratorSymbol) (.object iter)
  installMethods r r.stringIteratorProto [(lit "next",0,.stringNext)]
  installTag r r.stringIteratorProto (lit "String Iterator")

theorem suffix (r : Realm) (extra : LegacyBuiltins) :
    Family.Ends (complete r) (installString r extra) := by
  simp only [installString,Bind.bind]
  repeat first | exact .here | (apply Family.Ends.before;intro)

theorem last_stage {δ : Dispatch} {h f : Heap} {r : Realm} {extra : LegacyBuiltins}
    (run : Runs δ h (installString r extra) f (.ok ())) :
    ∃ prior, Runs δ prior (complete r) f (.ok ()) := by
  have tail := suffix r extra
  generalize installString r extra = p at run tail
  induction tail generalizing h with
  | here => exact ⟨_,run⟩
  | before p k _ ih =>
    rcases Conventions.question_iff.mp run with ⟨_,x,_,done⟩|⟨_,_,bad⟩
    · exact ih x done
    · contradiction

theorem allocate (r : Realm) {h : Heap} (ready : Ready h (initial r)) :
    let last := build r h (initial r)
    Runs (stageDispatch r) h (batch r (initial r)) last (.ok ()) ∧
    last.objects r.stringIteratorProto = some (Family.base r) := by
  intro last
  refine ⟨batch_success _ _ _ ready,?_⟩
  refine inside r h _ ready.1 (.object r.stringIteratorProto (Family.base r)) ?_
  repeat first | exact .head _ | apply List.Mem.tail

def tagged (r : Realm) (id : ObjectId) :=
  data (Family.withNext r id) (.sym r.tagSymbol) (.string (lit "String Iterator")) false true

def linked (r : Realm) (c : Cell) (ctor : ObjectId) :=
  data c (.sym r.iteratorSymbol) (.object ctor)

def iteratorMethod (r : Realm) :=
  builtFunction r .stringIter r.functionProto 0 (lit "[Symbol.iterator]") (lit "[Symbol.iterator]")

def nextMethod (r : Realm) :=
  builtFunction r .stringNext r.functionProto 0 (lit "next") (lit "next")

theorem properties (r : Realm) (c : Cell) (ctor id : ObjectId) :
    let p := tagged r id
    p.flavor = .ordinary ∧ p.base.prototype = some r.iteratorProto ∧
      p.base.own (key "next") = some ⟨.data (.object id) true,false,true⟩ ∧
      p.base.own (.sym r.tagSymbol) = some ⟨.data (.string (lit "String Iterator")) false,false,true⟩ ∧
      p.base.own (key "constructor") = none ∧ p.base.order = [key "next",.sym r.tagSymbol] ∧
      (linked r c ctor).base.own (.sym r.iteratorSymbol) = some ⟨.data (.object ctor) true,false,true⟩ ∧
      (iteratorMethod r).base.own (key "name") = some (metadata (.string (lit "[Symbol.iterator]"))) ∧
      (iteratorMethod r).constructor = false ∧ (nextMethod r).constructor = false := by
  intro p
  exact ⟨rfl,rfl,rfl,by simp [p,tagged,data,Ordinary.put],rfl,rfl,
    by simp [linked,data,Ordinary.put],rfl,rfl,rfl⟩

/-- Defining a symbol key on the actual String exotic prototype takes
the ordinary branch of StringDefine, regardless of its string keys. -/
private theorem add_symbol (r : Realm) (h : Heap) (c : Cell) (ctor : ObjectId)
    (atTarget : h.objects r.stringProto = some c) (ext : c.base.extensible = true)
    (flavor : c.flavor = .string JSString.empty) (plain : c.typedArray = none)
    (empty : c.base.own (.sym r.iteratorSymbol) = none) :
    Runs (stageDispatch r) h (installData r.stringProto (.sym r.iteratorSymbol) (.object ctor))
      (h.set r.stringProto (linked r c ctor)) (.ok ()) := by
  refine .step (.invoke atTarget (body := saveChange r.stringProto c (true,(linked r c ctor).base)) ?_
    (.step (.write atTarget) .done)) .done
  simp only [stageDispatch,ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,stringBody,stringDefine,stringGetOwnProperty,Bind.bind,
    Ordinary.defineOwnProperty,empty,Descriptor.validate,ext]
  rfl

structure InstalledPair (r : Realm) (f : Heap) (source : Cell) (ctor id : ObjectId) : Prop where
  instanceProto : f.objects r.stringProto = some (linked r source ctor)
  iterProto : f.objects r.stringIteratorProto = some (tagged r id)
  factory : f.objects ctor = some (iteratorMethod r)
  next : f.objects id = some (nextMethod r)

theorem InstalledPair.methods {r : Realm} {f : Heap} {source : Cell} {ctor id : ObjectId}
    (p : InstalledPair r f source ctor id) :
    Installed f ctor r .stringIter ∧ Installed f id r .stringNext :=
  ⟨⟨_,p.factory,rfl,rfl,rfl⟩,⟨_,p.next,rfl,rfl,rfl⟩⟩

/-- Run the actual four final operations of installString on its two
different targets, preserving all unrelated addresses. -/
theorem install (r : Realm) {h : Heap} {c : Cell} {ctor id : ObjectId}
    (source : h.objects r.stringProto = some c) (ext : c.base.extensible = true)
    (flavor : c.flavor = .string JSString.empty) (plain : c.typedArray = none)
    (absent : c.base.own (.sym r.iteratorSymbol) = none)
    (iter : h.objects r.stringIteratorProto = some (Family.base r))
    (first : h.objects ctor = none) (second : h.objects id = none) (sep : ctor ≠ id) :
    ∃ f, Runs (stageDispatch r) h (complete r) f (.ok ()) ∧ InstalledPair r f c ctor id ∧
      f.generators = h.generators ∧ ∀ z, z ≠ r.stringProto → z ≠ r.stringIteratorProto →
        z ≠ ctor → z ≠ id → f.objects z = h.objects z := by
  let name := lit "[Symbol.iterator]"
  let h₁ := initialized h r ctor .stringIter r.functionProto 0 name name
  let h₂ := h₁.set r.stringProto (linked r c ctor)
  let h₃ := methodWrites r h₂ r.stringIteratorProto (Family.base r) id.id [(lit "next",0,.stringNext)]
  let f := h₃.set r.stringIteratorProto (tagged r id)
  have apart : r.stringProto ≠ r.stringIteratorProto := by
    intro eq
    rw [eq,iter] at source
    cases source;contradiction
  have same₁ (z : ObjectId) (other : z ≠ ctor) : h₁.objects z = h.objects z := by
    simp only [h₁,initialized,Heap.get_other _ _ _ _ other]
  have same₂ (z : ObjectId) (one : z ≠ r.stringProto) (two : z ≠ ctor) :
      h₂.objects z = h.objects z := (h₁.get_other _ _ _ one).trans (same₁ z two)
  have same₃ (z : ObjectId) (one : z ≠ r.stringIteratorProto) (two : z ≠ id) :
      f.objects z = h₂.objects z := by
    simp only [f,h₃,methodWrites,initialized,Heap.get_other _ _ _ _ one,Heap.get_other _ _ _ _ two]
  have src : h₁.objects r.stringProto = some c := (same₁ _ (decidedFresh first source)).trans source
  have tgt : h₂.objects r.stringIteratorProto = some (Family.base r) :=
    (same₂ _ apart.symm (decidedFresh first iter)).trans iter
  have free : h₂.objects id = none := (same₂ _ (decidedFresh second source).symm sep.symm).trans second
  have methods : Runs (stageDispatch r) h₂
      (installMethods r r.stringIteratorProto [(lit "next",0,.stringNext)]) h₃ (.ok ()) := by
    refine methods_success _ _ _ _ _ _ tgt ⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩ (by simp) (by intros;rfl) ?_
    intro j lo hi
    have eq : j = id.id := by simp at hi;omega
    rw [eq];exact free
  have visible : h₃.objects r.stringIteratorProto = some (Family.withNext r id) := Heap.get_set _ _ _
  refine ⟨f,?_,⟨?_,h₃.get_set _ _,?_,?_⟩,rfl,
    fun z a b u v => (same₃ z b v).trans (same₂ z a u)⟩
  · unfold complete
    apply Runs.bind_normal (unnamed_function r h ctor .stringIter r.functionProto 0 name first)
    apply Runs.bind_normal (add_symbol r h₁ c ctor src ext flavor plain absent)
    apply Runs.bind_normal methods
    exact add_data r h₃ _ _ (.sym r.tagSymbol) (.string (lit "String Iterator")) false true
      visible ⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩ rfl
  · exact (same₃ _ apart (decidedFresh second source)).trans (h₁.get_set _ _)
  · rw [same₃ _ (decidedFresh first iter).symm sep]
    exact (h₁.get_other _ _ _ (decidedFresh first source).symm).trans (Heap.get_set _ _ _)
  · have sep' := (decidedFresh second iter).symm
    exact (h₃.get_other _ _ _ sep').trans ((Heap.get_other _ _ _ _ sep').trans (Heap.get_set _ _ _))

end Ecma262.Runtime.StringIterators
