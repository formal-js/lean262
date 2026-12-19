module

public import Ecma262.Runtime.RegExpMatchAllAudit.Pop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit.Reentry
open ReferenceRecords RegExpReplaceAudit PromiseAudit StandardObjects
open Enumeration (publish hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 195000

def obj : ObjectId := ⟨1500⟩
def rx : ObjectId := ⟨1501⟩
def getter : ObjectId := ⟨1502⟩
def bound : ObjectId := ⟨1503⟩
def constant : ObjectId := ⟨1504⟩
def fn : ObjectId := ⟨1505⟩
def inner : ObjectId := ⟨1506⟩
def outer : ObjectId := ⟨1507⟩

def current (s : JSString) : RegExpIterator := slots rx s (lit "gu")
def consumed (r : Realm) (s : JSString) := finish (iterator r (current s)) (current s)

def rebound (r : Realm) : Cell :=
  {base := ((Ordinary.create (some r.functionProto)).put lengthKey
      (metadata (.number .zero))).put (key "name") (metadata (.string (lit "bound next"))),
   callable := true,flavor := .bound fn (.object obj) []}

def firstRead (h : Heap) := popped h rx (matcher getter bound constant) (key "1") 1
def secondRead (h : Heap) := popped (firstRead h) rx (reduced getter bound constant) (key "0") 0

def ended (r : Realm) (s : JSString) (h : Heap) :=
  publish r ((secondRead h).set obj (consumed r s)) inner .undefined true

def base : Cell := {base := Ordinary.create none}

structure Scene (r : Realm) (s : JSString) (h : Heap) : Prop where
  iter : h.objects obj = some (iterator r (current s))
  regex : h.objects rx = some (matcher getter bound constant)
  accessor : Code r h getter (.array .pop)
  method : Code r h fn (.regExpMethod .iteratorNext)
  again : h.objects bound = some (rebound r)
  constantNull : Code r h constant (.promiseClosure (.thunk .null false))
  innerFresh : h.objects inner = none
  outerFresh : h.objects outer = none
  intrinsic : r.objectProto = ⟨116⟩
  proto : h.objects ⟨116⟩ = some base

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h : Heap} {s : JSString}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Scene.enter (scene : Scene r s h) (id : ObjectId) : Scene r s (entered r id h) :=
  ⟨scene.iter,scene.regex,⟨scene.accessor.live⟩,⟨scene.method.live⟩,scene.again,
    ⟨scene.constantNull.live⟩,scene.innerFresh,scene.outerFresh,scene.intrinsic,scene.proto⟩

theorem Scene.null (scene : Scene r s h) :
    execute dispatch r rx s (firstRead h) (secondRead h) (.ok none) := by
  have getterCode : Code r (firstRead h) getter (.array .pop) := ⟨scene.accessor.live⟩
  have obtained := second (initial := initial) (opts := opts) (host := host) (policy := policy)
    getterCode (bound := bound) (constant := constant) (obj := rx) (Heap.get_set ..)
  have code : Code r (secondRead h) constant (.promiseClosure (.thunk .null false)) :=
    ⟨scene.constantNull.live⟩
  obtain ⟨_,found,_,_,callable⟩ := code.live
  have called : Runs dispatch (secondRead h) (call (.object constant) (.object rx) [.string s])
      (secondRead h) (.ok .null) := by
    rw [code.call_iff,active,GlobalAudit.restored]
    exact ⟨entered r constant (secondRead h),Runs.expose_normal _ .done,rfl⟩
  unfold RegExpReplaceAudit.execute
  refine .inl ⟨secondRead h,_,obtained,?_⟩
  simp only [callable_at found,callable,ite_true,←run_call]
  exact .inl ⟨_,.null,called,rfl,rfl⟩

def reframe (h : Heap) (stack : ContextStack) := {h with contexts := stack}

theorem throughRead (h : Heap) (stack : ContextStack) :
    reframe (firstRead h) stack = firstRead (reframe h stack) := rfl

theorem throughWrite (h : Heap) (o : ObjectId) (c : Cell) (stack : ContextStack) :
    reframe (h.set o c) stack = (reframe h stack).set o c := rfl

theorem throughEnd (r : Realm) (s : JSString) (h : Heap) (stack : ContextStack) :
    reframe (ended r s h) stack = ended r s (reframe h stack) := by
  simp only [ended,publish,secondRead,firstRead,popped,throughWrite]

theorem Scene.nested (scene : Scene r s h) (args : List Value) :
    Runs dispatch (firstRead h) (call (.object fn) (.object obj) args)
      (ended r s h) (.ok (.object inner)) := by
  have code : Code r (firstRead h) fn (.regExpMethod .iteratorNext) := ⟨scene.method.live⟩
  have found : (firstRead h).objects obj = some (iterator r (current s)) := scene.iter
  rw [next_ok code found (it := current s) rfl]
  let inside := entered r fn h
  have latest : (secondRead inside).objects obj = some (iterator r (current s)) := scene.iter
  have output : emit r .undefined true ((secondRead inside).set obj (consumed r s))
      (ended r s inside) (.ok (.object inner)) := ⟨inner,scene.innerFresh,rfl,rfl⟩
  refine ⟨ended r s inside,?_,?_⟩
  · have eq : entered r fn (firstRead h) = firstRead inside :=
      throughRead h (context r fn :: h.contexts)
    rw [eq]
    exact (stop (h := firstRead inside) (mid := secondRead inside) (f := ended r s inside) (r := r) (matched := none) (it := current s) (initial := initial) (opts := opts) (host := host)
      (policy := policy) rfl (scene.enter fn).null (.inl rfl) latest output).1
  · exact (throughEnd r s inside h.contexts).symm

/-- The first pop supplies a bound function that re-enters next on
this exact iterator. The inner RegExpExec pops the null-returning
function and exhausts it. The outer RegExpExec accepts the inner
iterator result object as a match. -/
theorem Scene.exec (scene : Scene r s h) :
    execute dispatch r rx s h (ended r s h) (.ok (some inner)) := by
  have obtained := first (initial := initial) (opts := opts) (host := host) (policy := policy)
    scene.accessor scene.regex
  have boundCell : (firstRead h).objects bound = some (rebound r) := scene.again
  have invoke : dispatchCall dispatch (.object bound) (.object rx) [.string s]
      (firstRead h) (ended r s h) (.ok (.object inner)) := by
    exact .inl ⟨_,_,⟨_,boundCell,rfl,rfl⟩,_,call (.object fn) (.object obj) [.string s],
      boundCell,rfl,scene.nested _⟩
  unfold RegExpReplaceAudit.execute
  refine .inl ⟨firstRead h,_,obtained,?_⟩
  simp only [callable_at boundCell]
  exact .inl ⟨_,.object inner,invoke,rfl,rfl⟩

end Ecma262.Runtime.RegExpMatchAllAudit.Reentry
