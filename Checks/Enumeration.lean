import Ecma262.Runtime.Enumeration

namespace Checks.Enumeration
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Enumeration

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def target : ObjectId := ⟨0⟩
def parent : ObjectId := ⟨1⟩
def x := lit "x"
def y := lit "y"
def z := lit "z"
def prop (enumerable : Bool) : Property := ⟨.data .null true,enumerable,true⟩
def empty := Ordinary.create none
def one := empty.put (.str x) (prop true)
def two := ((Ordinary.create (some parent)).put (.str x) (prop true)).put (.str y) (prop true)
def three := two.put (.str z) (prop true)
def observe := Guard.watch target [parent]

example : observe.write target empty one = observe := by rfl
example : observe.write parent empty one = .varying := by rfl
example : observe.write target one empty = .varying := by rfl
example : observe.write target one (one.put (.str x) (prop false)) = .varying := by rfl
example : observe.write target one (one.put (.str x) ⟨.data .undefined false,true,false⟩)
    = observe := by rfl
example : observe.write parent empty (empty.put (.sym ⟨3⟩) (prop false)) = .varying := by rfl
example : observe.write target empty (Ordinary.create (some parent)) = .varying := by rfl
example : (observe.write target one empty).write target empty one = .varying := by rfl
example : observe.write ⟨7⟩ one empty = observe := by rfl

def parentCell (flavor : Flavor) : Cell := {base := empty,flavor}
def child : Cell := {base := Ordinary.create (some parent)}

variable {δ : Dispatch} {h h' : Heap} {o id result : ObjectId} {c : Cell} (r : Realm)

theorem mapped_parent (root : h.objects target = some child)
    (mapped : h.objects parent = some (parentCell (.mappedArguments o))) :
    initialGuard h target observe := by
  refine ⟨rfl,.link (v := view child) (path := some [parent]) (by simp [root]) rfl ?_⟩
  exact .link (v := view (parentCell (.mappedArguments o))) (path := some [])
    (by simpa [child,view] using congrArg (Option.map view) mapped) rfl .root

theorem proxy_parent (root : h.objects target = some child)
    (proxy : h.objects parent = some (parentCell (.proxy none))) :
    initialGuard h target .varying := by
  refine .link (v := view child) (path := none) (by simp [root]) rfl ?_
  exact .exempt (v := view (parentCell (.proxy none)))
    (by simpa [child,view] using congrArg (Option.map view) proxy) rfl

example (slots : TypedArraySlots) : (view {base := empty,typedArray := some slots}).exceptional = true :=
  rfl
example (m : ModuleId) : (view (parentCell (.moduleNamespace m []))).exceptional = true := rfl
example : (view (parentCell .hostExotic)).exceptional = true := rfl
example : (view (parentCell (.string x))).exceptional = false := rfl
example : (view (parentCell .array)).exceptional = false := rfl

def waiting (o : ObjectId) (names : List JSString) (seen : List JSString := []) : ForInIterator :=
  {object := some o, objectVisited := true, remaining := names, visited := seen}

example : (schedule discover target (waiting target [y] [x])
    [.str x,.str z,.sym ⟨3⟩,.str y]).remaining = [y,z] := by rfl
example : (schedule {} target (waiting target [y] [x])
    [.str x,.str z,.sym ⟨3⟩,.str y]).remaining = [y] := by rfl
example : (schedule reversed target {object := some target}
    [.str x,.sym ⟨3⟩,.str y]).remaining = [y,x] := by rfl

def privateCell (o : ObjectId) (names : List JSString) (seen : List JSString := []) : Cell :=
  {base := empty,forInIterator := some (waiting o names seen)}

def plainResult (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}
def valueResult (r : Realm) (k : JSString) : Cell :=
  {base := (plainResult r).base.put (key "value") ⟨.data (.string k) true,true,true⟩}
def doneResult (r : Realm) (k : JSString) : Cell :=
  {base := (valueResult r k).base.put (key "done") ⟨.data (.boolean false) true,true,true⟩}
def delivered (r : Realm) (h : Heap) (result : ObjectId) (k : JSString) :=
  ((h.set result (plainResult r)).set result (valueResult r k)).set result (doneResult r k)

/-- No trigger, including the case where the target alone gained a key.
Even a requested reverse ordering gives the reference call's first key. -/
theorem reference_first (iter : h.objects id = some (privateCell o [x,y]))
    (sep : o ≠ id) (live : h.objects o = some c) (ordinary : c.flavor = .ordinary)
    (present : c.base.own (.str x) = some (prop true))
    (fresh : h.objects result = none) :
    let popped := h.set id (privateCell o [y])
    let seen := popped.set id (privateCell o [y] [x])
    Runs basic h (Enumeration.next r (.object id) (select (observe.write target two three) (some reversed)))
      (delivered r seen result x) (.ok (.object result)) := by
  intro popped seen
  have other : result ≠ id := by
    intro eq
    subst result
    rw [iter] at fresh
    contradiction
  have after : popped.objects o = some c := (h.get_other id o _ sep).trans live
  have here := h.get_set id (privateCell o [y])
  have avail : seen.objects result = none :=
    (popped.get_other id result _ other).trans ((h.get_other id result _ other).trans fresh)
  have a := seen.get_set result (plainResult r)
  have b := (seen.set result (plainResult r)).get_set result (valueResult r x)
  refine .loop (.stop ?_) .done
  refine .step (.read iter) (.step .resolve (.step (.read iter) (.step (.write iter) ?_)))
  refine .step (.invoke after (body := .done (some (prop true))) ?_ .done) ?_
  · simp [basic,ordinary,ordinaryBody,present]
  refine .step (.read here) (.step (.write here) (.step (.alloc avail) ?_))
  exact .step (.invoke a rfl (.step (.write a) .done))
    (.step (.invoke b rfl (.step (.write b) .done)) .done)

/-- After a removal, the same unprocessed list may instead yield y.
The descriptor and both writes come from an actual Runs derivation. -/
theorem reversed_first (iter : h.objects id = some (privateCell o [x,y]))
    (sep : o ≠ id) (live : h.objects o = some c) (ordinary : c.flavor = .ordinary)
    (present : c.base.own (.str y) = some (prop true))
    (fresh : h.objects result = none) :
    let shuffled := h.set id (privateCell o [y,x])
    let popped := shuffled.set id (privateCell o [x])
    let seen := popped.set id (privateCell o [x] [y])
    Allowed r basic (observe.write parent one empty) id h
      (delivered r seen result y) (.ok (.object result)) := by
  intro shuffled popped seen
  have other : result ≠ id := by
    intro eq
    subst result
    rw [iter] at fresh
    contradiction
  have after : popped.objects o = some c :=
    (shuffled.get_other id o _ sep).trans ((h.get_other id o _ sep).trans live)
  have first := h.get_set id (privateCell o [y,x])
  have here := shuffled.get_set id (privateCell o [x])
  have avail : seen.objects result = none := by
    simp [seen,popped,shuffled,Heap.set,other,fresh]
  have a := seen.get_set result (plainResult r)
  have b := (seen.set result (plainResult r)).get_set result (valueResult r y)
  refine ⟨some reversed,.loop (.more (h' := shuffled) (next := false) ?_ (.stop ?_)) .done⟩
  · exact .step (.read iter) (.step .resolve (.step (.read iter) (.step (.write iter) .done)))
  refine .step (.read first) (.step .resolve (.step (.read first) (.step (.write first) ?_)))
  refine .step (.invoke after (body := .done (some (prop true))) ?_ .done) ?_
  · simp [basic,ordinary,ordinaryBody,present]
  refine .step (.read here) (.step (.write here) (.step (.alloc avail) ?_))
  exact .step (.invoke a rfl (.step (.write a) .done))
    (.step (.invoke b rfl (.step (.write b) .done)) .done)


/-- No descriptor lookup on the parent is needed for a name shadowed
by the child's non-enumerable own property. No symbol is processed. -/
theorem hidden_shadows {h₁ h₂ h₃ h₄ h₅ : Heap}
    (childKeys : Runs δ h (invoke target .ownKeys) h₁ (.ok [.sym ⟨9⟩,.str x]))
    (hidden : Runs δ h₁ (invoke target (.own (.str x))) h₂ (.ok (some (prop false))))
    (up : Runs δ h₂ (invoke target .getProto) h₃ (.ok (some parent)))
    (parentKeys : Runs δ h₃ (invoke parent .ownKeys) h₄ (.ok [.str x]))
    (endChain : Runs δ h₄ (invoke parent .getProto) h₅ (.ok none)) :
    Answer δ h (.start target) h₅ {current := none,visited := [x]} none := by
  refine .more (.ownKeys rfl rfl childKeys) ?_
  refine .more (.descriptor (left := []) (right := []) rfl rfl (by simp [Frontier.start]) hidden) ?_
  refine .more (.parent rfl rfl up) ?_
  refine .more (.ownKeys rfl rfl parentKeys) ?_
  refine .more (.shadowed (left := []) (name := x) (right := []) rfl (.head _)) ?_
  exact .more (.parent rfl rfl endChain) (.done rfl rfl rfl)

/-- If the child property vanished between key discovery and lookup, an
enumerable property on the parent can still supply the very same name. -/
theorem absent_does_not_shadow {h₁ h₂ h₃ h₄ h₅ : Heap}
    (childKeys : Runs δ h (invoke target .ownKeys) h₁ (.ok [.str x]))
    (deleted : Runs δ h₁ (invoke target (.own (.str x))) h₂ (.ok none))
    (up : Runs δ h₂ (invoke target .getProto) h₃ (.ok (some parent)))
    (parentKeys : Runs δ h₃ (invoke parent .ownKeys) h₄ (.ok [.str x]))
    (visible : Runs δ h₄ (invoke parent (.own (.str x))) h₅ (.ok (some (prop true)))) :
    Answer δ h (.start target) h₅
      {current := some parent,unprocessed := some [],visited := [x],delivered := [x]} (some x) := by
  refine .more (.ownKeys rfl rfl childKeys) ?_
  refine .more (.descriptor (left := []) (right := []) rfl rfl (by simp [Frontier.start]) deleted) ?_
  refine .more (.parent rfl rfl up) ?_
  refine .more (.ownKeys rfl rfl parentKeys) ?_
  refine .more (.descriptor (left := []) (right := []) rfl rfl (by decide) visible) ?_
  exact .emit (left := []) (right := []) rfl

theorem abrupt_ownKeys (policy : Policy) (e : Value) (immediate : policy.plan = none)
    (iter : h.objects id = some {base := empty,forInIterator := some {object := some o}})
    (failed : Executes δ h (.invoke o .ownKeys) h' (.error (.thrown e))) :
    Runs δ h (Enumeration.next r (.object id) (some policy)) h' (.error (.thrown e)) := by
  simp only [Enumeration.next,immediate]
  exact .loop (.abrupt (.step (.read iter) (.step .resolve (.step failed .done)))) .done

end Checks.Enumeration
