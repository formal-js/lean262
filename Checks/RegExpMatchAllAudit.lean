import Ecma262.Runtime.RegExpMatchAllAudit
import Ecma262.Runtime.RegExpMatchAudit.Stack
import Ecma262.Runtime.RealmLayout

namespace Checks.RegExpMatchAllAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpMatchAllAudit
open RegExpMatchAllAudit.Reentry StandardObjects PromiseAudit ReferenceRecords
open Enumeration (hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def empty : Heap := {objects := fun _ => none,envs := fun _ => none}

def recursive (r : Realm) (s : JSString) : Heap :=
  let h := ((empty.set ⟨116⟩ base).set obj (iterator r (current s))).set rx
    (matcher getter bound constant)
  let h := (h.set getter (builtFunction r (.array .pop) r.functionProto 0 (lit "pop")
    (lit "pop"))).set bound (rebound r)
  let h := h.set constant (closure r (.thunk .null false) 0)
  h.set fn (builtFunction r (.regExpMethod .iteratorNext) r.functionProto 0 (lit "next") (lit "next"))

theorem scene (p : RealmLayout.Policies) (s : JSString) :
    Scene (RealmLayout.realm p) s (recursive (RealmLayout.realm p) s) := by
  let r := RealmLayout.realm p
  refine ⟨rfl,rfl,?_,?_,rfl,?_,rfl,rfl,rfl,rfl⟩
  · exact ⟨builtFunction r (.array .pop) r.functionProto 0 (lit "pop") (lit "pop"),rfl,rfl,rfl,rfl⟩
  · exact ⟨builtFunction r (.regExpMethod .iteratorNext) r.functionProto 0 (lit "next") (lit "next"),
      rfl,rfl,rfl,rfl⟩
  · exact ⟨closure r (.thunk .null false) 0,rfl,rfl,rfl,rfl⟩

/-- The accessor is Array.prototype.pop, the first returned method is
a bound next on this iterator, and the second returns null. The outer
call returns a match containing the inner result. The next call is done. -/
theorem reentry (p : RealmLayout.Policies) (s : JSString) :
    let r := RealmLayout.realm p
    let h := recursive r s
    let f := yielded r s h
    Runs (ecmaDispatch r) h (call (.object fn) (.object obj) []) f (.ok (.object outer)) ∧
    f.objects inner = some (hasDone r .undefined true) ∧
    f.objects outer = some (hasDone r (.object inner) false) ∧
    f.objects rx = some (shrunk (reduced getter bound constant) (key "0") 0) ∧
    Runs (ecmaDispatch r) f (call (.object fn) (.object obj) [.null])
      (Enumeration.publish r f ⟨1508⟩ .undefined true) (.ok (.object ⟨1508⟩)) := by
  intro r h f
  obtain ⟨ran,external,nested,_,further⟩ := (scene p s).run (initial := r) (opts := {})
    (host := {}) (policy := none) []
  refine ⟨ran,nested,external,rfl,?_⟩
  have follow := (further [([.null],.ok (.object ⟨1508⟩))]
    (Enumeration.publish r f ⟨1508⟩ .undefined true)).mpr ⟨_,⟨⟨1508⟩,rfl,rfl,rfl⟩,rfl⟩
  rw [Calls] at follow
  obtain ⟨_,exec,done⟩ := follow
  rw [Calls] at done
  rw [done]
  exact exec

namespace Custom
open RegExpMatchAllAudit.Alias
def methodId : ObjectId := ⟨1540⟩
def receiver : ObjectId := ⟨1541⟩
def carrier : ObjectId := ⟨1542⟩
def objectCtor : ObjectId := ⟨1543⟩
def result : ObjectId := ⟨1544⟩
def methodCell (r : Realm) :=
  builtFunction r (.regExpMethod .matchAll) r.functionProto 1 (lit "[Symbol.matchAll]")
    (lit "[Symbol.matchAll]")

def sample (r : Realm) (flags : JSString) (w : Bool) : Heap :=
  let h := ((empty.set methodId (methodCell r)).set carrier (holder r objectCtor)).set
    objectCtor (Alias.constructor r)
  (h.set constant (closure r (.thunk .null false) 0)).set receiver (original carrier constant flags w)

theorem species (r caller : Realm) (s flags : JSString) :
    let h := sample r flags true
    let m := h.set receiver (RegExpInstances.reset (original carrier constant flags true))
    let f := m.set result (iterator r (slots receiver s flags))
    Runs (ecmaDispatch caller) h (call (.object methodId) (.object receiver) [.string s])
      f (.ok (.object result)) ∧
    f.objects receiver = some (RegExpInstances.reset (original carrier constant flags true)) ∧
    f.objects result = some (iterator r (slots receiver s flags)) ∧
    Runs (ecmaDispatch caller) (sample r flags false)
      (call (.object methodId) (.object receiver) [.string s])
      ((sample r flags false).set result (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object result))) := by
  intro h m f
  have setup (w : Bool) : Setup r (sample r flags w) receiver carrier objectCtor constant flags w :=
    ⟨rfl,rfl,rfl⟩
  have code (w : Bool) : Code r (sample r flags w) methodId (.regExpMethod .matchAll) :=
    ⟨methodCell r,rfl,rfl,rfl,rfl⟩
  exact ⟨Alias.create (setup true) (code true) rfl (by decide) s,rfl,rfl,
    Alias.locked (setup false) (code false) rfl s⟩

end Custom

namespace Empty
open RegExpReplaceAudit
open RegExpMatchAudit.Stack (Pop withIndex once first assign_ok)
open StandardConstructors.Generic (readOwn)
set_option exponentiation.threshold 2200

def captured : Cell :=
  {base := (Ordinary.create none).put (key "0") ⟨.data (.string JSString.empty) true,true,true⟩}

def initial (r : Realm) (s : JSString) (unicode : Bool) : Heap :=
  let h := (empty.set fn (builtFunction r (.regExpMethod .iteratorNext) r.functionProto
    0 (lit "next") (lit "next"))).set getter (builtFunction r (.array .pop) r.functionProto
    0 (lit "pop") (lit "pop"))
  let g := (h.set obj (iterator r ⟨rx,s,true,unicode,false⟩)).set inner captured
  g.set rx (RegExpMatchAudit.Stack.fresh getter JSString.empty (.object inner))

def popped (h : Heap) :=
  RegExpMatchAudit.Stack.popped h rx
    (RegExpMatchAudit.Stack.fresh getter JSString.empty (.object inner)) (key "1") 1

def advanced (h : Heap) (n : Nat) :=
  (popped h).set rx (withIndex (once getter JSString.empty (.object inner)) (.number (.ofInt n)))

private theorem restore (r : Realm) (h : Heap) (n : Nat) :
    reframe (Enumeration.publish r (advanced (entered r fn h) n) outer (.object inner) false)
      h.contexts = Enumeration.publish r (advanced h n) outer (.object inner) false := by
  have same : reframe (entered r fn h) h.contexts = h := rfl
  simp only [Enumeration.publish,advanced,popped,RegExpMatchAudit.Stack.popped,Ecma262.Runtime.RegExpMatchAllAudit.Reentry.throughWrite,same]

/-- A user-provided exec (borrowed pop) returns an object containing
the empty string. The public next call advances the matcher's lastIndex
in the previously captured mode and yields that same result object. -/
theorem call_next (r : Realm) (s : JSString) (unicode : Bool) :
    let n := RegExp.advanceStringIndex s 0 unicode
    let h := initial r s unicode
    Runs (ecmaDispatch r) h (call (.object fn) (.object obj) [])
      (Enumeration.publish r (advanced h n) outer (.object inner) false) (.ok (.object outer)) := by
  intro n h
  let it : RegExpIterator := ⟨rx,s,true,unicode,false⟩
  let a := entered r fn h
  let m := popped a
  let z := advanced a n
  have code : Code r h fn (.regExpMethod .iteratorNext) :=
    ⟨builtFunction r (.regExpMethod .iteratorNext) r.functionProto 0 (lit "next") (lit "next"),
      rfl,rfl,rfl,rfl⟩
  have found : h.objects obj = some (iterator r it) := rfl
  have pop : Pop r a getter :=
    ⟨builtFunction r (.array .pop) r.functionProto 0 (lit "pop") (lit "pop"),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have exec : RegExpReplaceAudit.execute (ecmaDispatch r) r rx s a m (.ok (some inner)) :=
    (RegExpMatchAudit.Stack.first getter JSString.empty (.object inner)).execute pop rfl s ⟨rfl,rfl⟩
  have emptyText : Runs (ecmaDispatch r) m (get inner (key "0")) m (.ok (.string JSString.empty)) :=
    readOwn (c := captured) (w := true) (e := true) (config := true) rfl rfl rfl rfl
  have text : matchText (ecmaDispatch r) r inner m m (.ok JSString.empty) :=
    .inl ⟨_,_,Conventions.method_iff.mp emptyText,rfl,rfl⟩
  have latest : m.objects rx = some (once getter JSString.empty (.object inner)) := Heap.get_set ..
  have getIndex : Runs (ecmaDispatch r) m (get rx (key "lastIndex")) m (.ok (.number .zero)) :=
    readOwn (w := true) (e := false) (config := false) latest rfl rfl rfl
  have pos : readLength (ecmaDispatch r) r rx (key "lastIndex") m m (.ok 0) :=
    .inl ⟨_,_,Conventions.method_iff.mp getIndex,.inl ⟨_,.finite 0,⟨rfl,rfl⟩,rfl,rfl⟩⟩
  have set : writeIndex (ecmaDispatch r) rx (.ofInt n) m z (.ok ()) :=
    assign_ok (old := .number .zero) latest rfl rfl rfl _ r
  have more : observeMatch (ecmaDispatch r) r it inner m z (.ok ()) :=
    .inl ⟨_,_,text,.inl ⟨_,_,pos,set⟩⟩
  rw [next_ok code found (it := it) rfl]
  refine ⟨Enumeration.publish r z outer (.object inner) false,?_,(restore r h n).symm⟩
  exact (step_cases (it := it) rfl).mpr (.inr (.inr ⟨m,inner,exec,
    .inl ⟨z,(),more,outer,rfl,rfl,rfl⟩⟩))

def pair : JSString := ⟨[0xd83d,0xde00],by decide⟩
def lone : JSString := ⟨[0xd83d,0x61],by decide⟩

theorem unicode_cases (r : Realm) :
    let run := fun s u n => Runs (ecmaDispatch r) (initial r s u) (call (.object fn) (.object obj) [])
      (Enumeration.publish r (advanced (initial r s u) n) outer (.object inner) false)
      (.ok (.object outer))
    run pair true 2 ∧ run pair false 1 ∧ run lone true 1 :=
  ⟨call_next r pair true,call_next r pair false,call_next r lone true⟩

end Empty
end Checks.RegExpMatchAllAudit
