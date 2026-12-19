import Ecma262.Runtime.InvariantAudit.Contract

namespace Checks.InvariantAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Invariants Ecma262.Runtime.InvariantAudit
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private def child : ObjectId := ⟨31⟩
private def parent : ObjectId := ⟨72⟩
private def keyName : Key := key "owned"
private def atPair (o : ObjectId) := o = child ∨ o = parent

private def original : Cell := {base := Ordinary.create (some parent)}
private def inherited : Property := ⟨.data .null true,true,false⟩
private def proto : Cell := {base := (Ordinary.create none).put keyName inherited}
private def stored (v : Value) : Cell :=
  {base := original.base.put keyName (dataDescriptor v).complete}
private def fixed (v : Value) : Cell :=
  {base := (stored v).base.preventExtensions}

private def start (h : Heap) := (h.set child original).set parent proto
private def middle (h : Heap) (v : Value) := (start h).set child (stored v)
private def last (h : Heap) (v : Value) := (middle h v).set child (fixed v)

private theorem loc_child (h : Heap) : (start h).objects child = some original :=
  (Heap.get_other _ parent child _ (by decide)).trans (Heap.get_set ..)

private theorem loc_parent (h : Heap) : (start h).objects parent = some proto :=
  Heap.get_set ..

private theorem ready (h : Heap) : Region atPair (start h) := by
  intro o c live mem
  rcases mem with rfl|rfl
  · rw [loc_child] at live
    cases live
    refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,Or.inr rfl⟩
    simp [Clean,original,Ordinary.create]
  rw [loc_parent] at live
  cases live
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,True.intro⟩
  intro j p f
  by_cases e : j = keyName
  · simp [proto,Ordinary.put,e] at f
    cases f
    trivial
  simp [proto,Ordinary.put,Ordinary.create,e] at f

private theorem direct {δ : Dispatch} (uses : Implements δ) (h : Heap) (v : Value) :
    Runs δ (start h) (invoke child (.set keyName v (.object child))) (middle h v) (.ok true) := by
  have a := loc_child h
  have b := loc_parent h
  have ac : Plain original := ⟨rfl,rfl,rfl,rfl⟩
  have bc : Plain proto := ⟨rfl,rfl,rfl,rfl⟩
  refine .step (.invoke a (body := ordinarySet child keyName v (.object child))
    (uses _ _ _ ac _) ?_) .done
  refine .step (.invoke a (body := .done none) (uses _ _ _ ac _) .done) ?_
  refine .step (.invoke a (body := .done (some parent)) (uses _ _ _ ac _) .done) ?_
  refine .step (.invoke b (body := ordinarySet parent keyName v (.object child))
    (uses _ _ _ bc _) ?_) .done
  have own : proto.base.own keyName = some inherited := by simp [proto,Ordinary.put]
  refine .step (.invoke b (body := .done (some inherited)) ?_ .done) ?_
  · rw [uses _ _ _ bc]
    simp [ordinaryBody,own]
  refine .step (.invoke a (body := .done none) (uses _ _ _ ac _) .done) ?_
  exact .step (.invoke a (body := saveChange child original
    (original.base.defineOwnProperty keyName (dataDescriptor v))) (uses _ _ _ ac _)
    (.step (.write a) .done)) .done

private def test (h : Heap) (v : Value) : List Invocation :=
  [⟨start h,start h,normal parent (.own keyName) (some inherited)⟩,
   ⟨start h,middle h v,normal child (.set keyName v (.object child)) true⟩,
   ⟨middle h v,last h v,normal child .prevent true⟩,
   ⟨last h v,last h v,normal child .ownKeys [keyName]⟩,
   ⟨last h v,last h v,normal parent (.own keyName) (some inherited)⟩]

private theorem execution {δ : Dispatch} (uses : Implements δ) (r : Realm) (h : Heap) (v : Value) :
    Trace r δ (fun _ => False) (start h) (test h v) (last h v) := by
  have ac : Plain (stored v) := ⟨rfl,rfl,rfl,rfl⟩
  have bc : Plain proto := ⟨rfl,rfl,rfl,rfl⟩
  have fc : Plain (fixed v) := ⟨rfl,rfl,rfl,rfl⟩
  have a := loc_child h
  have b := loc_parent h
  have m : (middle h v).objects child = some (stored v) := Heap.get_set ..
  have l : (last h v).objects child = some (fixed v) := Heap.get_set ..
  have p : (last h v).objects parent = some proto := by
    rw [last,Heap.get_other _ _ _ _ (by decide),middle,Heap.get_other _ _ _ _ (by decide)]
    exact b
  have get {s : Heap} (present : s.objects parent = some proto) :
      Runs δ s (invoke parent (.own keyName)) s (.ok (some inherited)) := by
    refine .step (.invoke present (body := .done (some inherited)) ?_ .done) .done
    rw [uses _ _ _ bc]
    simp [ordinaryBody,proto,Ordinary.put]
  have close : Runs δ (middle h v) (invoke child .prevent) (last h v) (.ok true) :=
    .step (.invoke m (body := saveChange child (stored v) (true,(stored v).base.preventExtensions))
      (uses _ _ _ ac _) (.step (.write m) .done)) .done
  have one : (fixed v).base.ownPropertyKeys = [keyName] := by
    have perm : (fixed v).base.ownPropertyKeys.Perm [keyName] :=
      ordinaryKeysPerm (fixed v).base
    exact List.perm_singleton.mp perm
  have keys : Runs δ (last h v) (invoke child .ownKeys) (last h v) (.ok [keyName]) :=
    .step (.invoke l (body := .done [keyName]) (by rw [uses _ _ _ fc];simp [ordinaryBody,one]) .done) .done
  unfold test
  refine .cons (step := ⟨_,_,normal parent (.own keyName) (some inherited)⟩)
    (.inl ⟨⟨rfl,⟨_,b,rfl⟩,Runs.expose_normal _ (get b)⟩,True.intro⟩) ?_
  refine .cons (step := ⟨_,_,normal child (.set keyName v (.object child)) true⟩)
    (.inl ⟨⟨rfl,⟨_,a,rfl⟩,Runs.expose_normal _ (direct uses h v)⟩,True.intro⟩) ?_
  refine .cons (step := ⟨_,_,normal child .prevent true⟩)
    (.inl ⟨⟨rfl,⟨_,m,rfl⟩,Runs.expose_normal _ close⟩,True.intro⟩) ?_
  refine .cons (step := ⟨_,_,normal child .ownKeys [keyName]⟩)
    (.inl ⟨⟨rfl,⟨_,l,rfl⟩,Runs.expose_normal _ keys⟩,True.intro⟩) ?_
  exact .cons (step := ⟨_,_,normal parent (.own keyName) (some inherited)⟩)
    (.inl ⟨⟨rfl,⟨_,p,rfl⟩,Runs.expose_normal _ (get p)⟩,True.intro⟩) .nil

private theorem bounded (h : Heap) (v : Value) : ScopedTrace atPair (test h v) := by
  simp [ScopedTrace,test,scopedStep,normal,atPair,valid,Local,Receiver]

/-- Start with arbitrary outside cells. An inherited writable,
non-configurable data property permits creation on the receiver.
Closing the receiver leaves the original prototype descriptor intact. -/
example (h : Heap) (r : Realm) (v : Value) :
    Conforms atPair (ecmaDispatch r) initial (start h) (test h v) (last h v) :=
  (ecma_region r {} {} none (ready h) _ _
    (execution (ecma r {} {} none) r h v) (bounded h v)).1

example (h : Heap) (r : Realm) (v : Value) (outside : ObjectId)
    (a : outside ≠ child) (b : outside ≠ parent) :
    (last h v).objects outside = h.objects outside := by
  have conforms := (ecma_region r {} {} none (ready h) _ _
    (execution (ecma r {} {} none) r h v) (bounded h v)).1
  rw [conforms.frame outside (by simp [atPair,a,b]),start,Heap.get_other _ _ _ _ b,
    Heap.get_other _ _ _ _ a]

example (r : Realm) (h f : Heap) (plain : PlainHeap h) (items : List Invocation)
    (runs : Trace r (ecmaDispatch r) (fun _ => False) h items f) (inputs : Inputs items) :
    respects (ecmaDispatch r) initial items ∧ persistentAbsence (ecmaDispatch r) initial items :=
  ecma_histories r {} {} none plain items f runs inputs

example (h : Heap) (r : Realm) (o : ObjectId) :
    ¬ essentialInvariants r (ecmaDispatch r) (h.set o Raw.empty)
      (rawRealized r (ecmaDispatch r)) :=
  Raw.unrestricted_ecma r {} {} none (Heap.get_set ..) keyName

example (h : Heap) (o : ObjectId) :
    ¬ Inputs (Raw.events (h.set o Raw.empty) o keyName) := by
  intro ok
  exact Raw.bad_descriptor (Heap.get_set h o Raw.empty) keyName (ok _ (.head _))

example (r : Realm) (h : Heap) (plain : PlainHeap h) :
    essentialInvariants r (ecmaDispatch r) h :=
  (ecma_behavior r {} {} none plain).essential

example (r : Realm) (h : Heap) (o : ObjectId) :
    ¬ Trace r (ecmaDispatch r) (fun _ => False) (h.set o Raw.empty)
      (Raw.events (h.set o Raw.empty) o keyName)
      (Raw.after (h.set o Raw.empty) o keyName) :=
  Raw.outside r _ (Heap.get_set h o Raw.empty) keyName

example (h : Heap) (o : ObjectId) (fn : Cell) (live : h.objects o = some fn)
    (canCall : fn.callable = true) (k : Key) (enum conf : Option Bool) :
    wellTyped h (.defineOwn k ⟨.accessor (some (some o)) (some (some o)),enum,conf⟩) := by
  have ok := (callable_some h o).mpr ⟨fn,live,canCall⟩
  exact ⟨ok,ok⟩

example (h : Heap) (k : Key) (enum conf : Option Bool) :
    wellTyped h (.defineOwn k ⟨.accessor none (some none),enum,conf⟩) :=
  ⟨callable_none h,callable_none h⟩

example (h : Heap) (k : Key) (d : Descriptor) (v : Value)
    (field : d.fields = .data (some v) none) : wellTyped h (.defineOwn k d) := by
  simp [wellTyped,descriptorInput,field]

example (h : Heap) (o : ObjectId) (fn : Cell) (live : h.objects o = some fn)
    (canConstruct : fn.constructor = true) (args : List Value) :
    wellTyped h (.construct args o) := ⟨fn,live,canConstruct⟩

example (h : Heap) (o : ObjectId) (fn : Cell) (live : h.objects o = some fn)
    (cannot : fn.constructor = false) (args : List Value) :
    ¬ wellTyped h (.construct args o) := by
  rintro ⟨f,eq,b⟩
  rw [live] at eq
  cases eq
  rw [cannot] at b
  contradiction

example (h : Heap) (p : Property) (d : Descriptor) (extensible : Bool) (q : Property)
    (before : populated h p) (input : descriptorInput h d)
    (run : d.validate extensible (some p) = some q) : populated h q :=
  populated_validate (by rintro _ eq;cases eq;exact before) input run

end Checks.InvariantAudit
