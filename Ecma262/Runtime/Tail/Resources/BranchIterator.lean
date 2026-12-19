module

public import Ecma262.Runtime.GeneratorAudit.RoundTrip
public import Ecma262.Runtime.Tail.Resources.LexicalHistory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Branch
open GeneratorAudit (marked changed afterYield installedFrame blank)
open Enumeration (publish hasDone)
open Lexical (atStack)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {h f : Heap} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {g obj : ObjectId}
  {ctx : ExecutionContext} {v : Value}
local notation "machine" => ecmaDispatch initial opts host policy

abbrev Next (r : Realm) (h : Heap) :=
  PromiseAudit.Code r h r.generatorNext (.generatorMethod false .next)

def record (r : Realm) (g : ObjectId) : IteratorRecord := ⟨g,.object r.generatorNext,false⟩

def listStart (h : Heap) (r : Realm) (ctx : ExecutionContext) (v : Value) (g : ObjectId) :=
  installedFrame h g r.iteratorProto none {base := Ordinary.create none} ctx
    (listIteratorBody r [v])

theorem make_list (top : h.contexts.head? = some ctx) (free : h.objects g = none)
    (clear : h.generators g = none) :
    Runs machine h (createListIteratorRecord r [v]) (listStart h r ctx v g) (.ok (record r g)) := by
  have make : Runs machine h (createIteratorFromClosure (listIteratorBody r [v]) none r.iteratorProto)
      (listStart h r ctx v g) (.ok g) :=
    (GeneratorAudit.creation ..).mpr ⟨ctx,g,top,free,clear,rfl,rfl⟩
  exact make.bind_normal .done

private theorem singleton (r : Realm) (v : Value) :
    listIteratorBody r [v] = (do
      let o ← createIterResultObject r v false
      let _ ← Program.issue (.yieldValue (.object o))
      return .normal (some .undefined)) := by
  simp only [listIteratorBody,List.forIn_cons,List.forIn_nil,Bind.bind,Program.bind_assoc]
  rfl

def resumeList (answer : Outcome Value) : Statement :=
  Program.bind (Program.endWith answer) (fun _ => .done (.normal (some .undefined)))

theorem yields (fresh : h.objects obj = none) :
    Suspends machine h (listIteratorBody r [v]) (publish r h obj v false)
      (.yielding (.object obj)) resumeList := by
  rw [singleton]
  have make : Runs machine h (createIterResultObject r v false) (publish r h obj v false)
      (.ok obj) := (Enumeration.create_iff (fun _ _ _ _ _ => rfl)).mpr ⟨obj,fresh,rfl,rfl⟩
  exact SimpleAudit.before make .yielded

def listCell (r : Realm) := GeneratorFunctions.initial false r.iteratorProto
def listSlots : GeneratorSlots := {asynchronous := false}
def parked (ctx : ExecutionContext) (g : ObjectId) := {(blank ctx) with generator := some g}

def spent (h : Heap) (r : Realm) (ctx : ExecutionContext) (v : Value) (g obj : ObjectId) :=
  let start := PromiseAudit.entered r r.generatorNext h
  let begin := (marked start g (listCell r) listSlots).beginGenerator g (parked ctx g)
  let mid := publish r begin obj v false
  let yielded := afterYield mid start.contexts g (parked ctx g) resumeList (.object obj)
    (changed (listCell r) listSlots .executing) {listSlots with state := .executing}
  atStack yielded h.contexts

theorem next (code : Next r h) (live : h.objects g = some (listCell r))
    (saved : h.generators g = some (GeneratorFunctions.frame (blank ctx) g (listIteratorBody r [v])))
    (fresh : h.objects obj = none) :
    Runs machine h (call (.object r.generatorNext) (.object g) [])
      (spent h r ctx v g obj) (.ok (.object obj)) := by
  let start := PromiseAudit.entered r r.generatorNext h
  let begin := (marked start g (listCell r) listSlots).beginGenerator g (parked ctx g)
  let mid := publish r begin obj v false
  let yielded := afterYield mid start.contexts g (parked ctx g) resumeList (.object obj)
    (changed (listCell r) listSlots .executing) {listSlots with state := .executing}
  have seen : start.objects g = some (listCell r) := live
  have frame : start.generators g =
      some (GeneratorFunctions.frame (blank ctx) g (listIteratorBody r [v])) := saved
  have diff : g ≠ obj := by rintro rfl;rw [live] at fresh;contradiction
  have unused : begin.objects obj = none :=
    (Heap.get_other _ _ _ _ diff.symm).trans fresh
  have stored : mid.objects g = some (changed (listCell r) listSlots .executing) := by
    simp only [mid,publish,Heap.get_other _ _ _ _ diff]
    exact Heap.get_set ..
  have run : Runs machine start (generatorMethod r .next (.object g) .undefined) yielded
      (.ok (.object obj)) := by
    change ReferenceRecords.run machine _ _ _ _
    rw [GeneratorAudit.method_iff,GeneratorAudit.accepted seen rfl rfl rfl (by decide)]
    refine (GeneratorAudit.entered_iff (r := r) (input := .ok .undefined) seen rfl frame).mpr ?_
    exact ⟨mid,_,_,stored,rfl,.inr ⟨_,_,_,yields unused,rfl,rfl,rfl⟩⟩
  rw [code.call_iff]
  exact withContext_restores _ _ _ _ _ _ (run.expose_normal r)

theorem step (code : Next r h) (live : h.objects g = some (listCell r))
    (saved : h.generators g = some (GeneratorFunctions.frame (blank ctx) g (listIteratorBody r [v])))
    (fresh : h.objects obj = none) :
    Runs machine h (Destructuring.stepValue r (record r g)) (spent h r ctx v g obj)
      (.ok (record r g,.ok v)) := by
  let last := spent h r ctx v g obj
  have diff : obj ≠ g := by rintro rfl;rw [live] at fresh;contradiction
  have reply : last.objects obj = some (hasDone r v false) := by
    change (Heap.set _ g _).objects obj = _
    rw [Heap.get_other _ _ _ _ diff]
    exact Heap.get_set ..
  have advance : Runs machine h (record r g).next last (.ok (record r g,.ok obj)) :=
    (next code live saved fresh).capture.bind_normal .done
  have done : Runs machine last (iteratorComplete r obj) last (.ok false) :=
    .step (.invoke reply rfl (.step (.invoke reply rfl .done) .done)) .done
  have value : Runs machine last (iteratorValue obj) last (.ok v) :=
    .step (.invoke reply rfl (.step (.invoke reply rfl .done) .done)) .done
  have take : Runs machine h ((record r g).step r) last (.ok (record r g,.ok (some obj))) :=
    advance.bind_normal (done.capture.bind_normal .done)
  have read : Runs machine h ((record r g).stepValue r) last (.ok (record r g,.ok (some v))) :=
    take.bind_normal (value.capture.bind_normal .done)
  exact read.bind_normal .done

end Ecma262.Runtime.Tail.Resources.Branch
