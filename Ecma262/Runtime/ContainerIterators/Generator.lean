module

public import Ecma262.Runtime.ContainerIterators.Cursor

@[expose] public section

namespace Ecma262.Runtime.ContainerIterators
open Collections ClosureIterators
open Enumeration (publish hasDone)
open StandardConstructors.Generic (pushed lift)

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

namespace Mode

def cell (q : Mode α) (r : Realm) (state : GeneratorState) : Cell :=
  {base := Ordinary.create (some (prototype r q.tag)),
   generatorSlots := some {asynchronous := false,brand := some (brand q.tag),state}}

def initialFrame (q : Mode α) (r : Realm) (o g : ObjectId) : GeneratorFrame :=
  ⟨{realm := r,generator := some g},fun _ => Program.repeatFrom 0 (q.body r o)⟩

def created (q : Mode α) (r : Realm) (h : Heap) (o g : ObjectId) :=
  (h.set g (q.cell r .suspendedStart)).storeFrame g (some (q.initialFrame r o g))

def status (i : Nat) := if i = 0 then GeneratorState.suspendedStart else .suspendedYield

/-- In particular, there is no entry snapshot in the representation.
A cell write to the original collection preserves this witness. -/
structure Active (q : Mode α) (r : Realm) (h : Heap) (o g : ObjectId) (i : Nat) : Prop where
  distinct : o ≠ g
  live : h.objects g = some (q.cell r (status i))
  saved : ∃ frame, h.generators g = some frame ∧
    frame.resume (.ok .undefined) = Program.repeatFrom i (q.body r o)

structure Finished (q : Mode α) (r : Realm) (h : Heap) (g : ObjectId) : Prop where
  live : h.objects g = some (q.cell r .completed)
  released : h.generators g = none

variable {q : Mode α} {h f : Heap} {o g id fn pairId : ObjectId} {c : Cell}
    {xs : Entries α} {i j : Nat} {k : Value} {v : α}
    {r caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem Active.mutate (x : q.Active r h o g i) (update : Cell) :
    q.Active r (h.set o update) o g i :=
  ⟨x.distinct,(h.get_other _ _ _ x.distinct.symm).trans x.live,x.saved⟩

theorem Finished.mutate (x : q.Finished r h g) (sep : o ≠ g) (update : Cell) :
    q.Finished r (h.set o update) g :=
  ⟨(h.get_other _ _ _ sep.symm).trans x.live,x.released⟩

theorem creation (installed : Installed h fn r q.method)
    (source : h.objects o = some c) (slot : q.slot c = some xs)
    (free : h.objects g = none) (clean : h.generators g = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) args)
      (q.created r h o g) (.ok (.object g)) ∧ (q.Active r (q.created r h o g) o g 0) ∧
      (q.created r h o g).objects o = some c := by
  obtain ⟨method,found,realm,code,yes⟩ := installed.live
  have sep : o ≠ g := by rintro rfl;rw [free] at source;contradiction
  refine ⟨?_,⟨sep,h.get_set _ _,⟨q.initialFrame r o g,?_,?_⟩⟩,(h.get_other _ _ _ sep).trans source⟩
  · refine lift (final := q.created r (pushed r h fn) o g) found realm code yes ?_
    have seen : (pushed r h fn).objects o = some c := source
    cases q <;> refine .step (.read seen) ?_ <;> simp only [Mode.slot] at slot <;>
      simp only [Program.bind,slot] <;>
      exact .step (.alloc free) (.step .contexts (.step .resolve (.step .contexts
        (.step .replaceContexts (.step .contexts (.step .replaceContexts
          (.saveGenerator clean (.step .replaceContexts .done))))))))
  · exact show (q.created r h o g).generators g = some (q.initialFrame r o g) from by
      simp [created,Heap.storeFrame]
  · rfl

def execute (q : Mode α) (r : Realm) (h : Heap) (g : ObjectId) :=
  h.set g (q.cell r .executing)

def closed (q : Mode α) (r : Realm) (h : Heap) (g : ObjectId) :=
  ((q.execute r h g).storeFrame g none).set g (q.cell r .completed)

theorem beginNext (active : q.Active r h o g i) (args : List Value) {d : Dispatch} {answer : Value}
    (work : Runs d (q.execute r (pushed owner h fn) g)
      (Program.bind (Program.issue (.driveGenerator g (.ok .undefined))) (fun event =>
        match event with
        | .paused (.yielding v) => do setGeneratorState g .suspendedYield; return v
        | .paused (.awaitAt _) => required none
        | .finish completion => do
          setGeneratorState g .completed
          finishedGenerator owner completion)) f (.ok answer)) :
    Runs d (pushed owner h fn) (builtinCall owner fn q.successor (.object g) args opts)
      f (.ok answer) := by
  have live : (pushed owner h fn).objects g = some (q.cell r (status i)) := active.live
  have eq : builtinCall owner fn q.successor (.object g) args opts =
      ClosureIterators.next owner q.tag (.object g) := by cases q <;> rfl
  rw [eq]
  refine .step (.read live) ?_
  cases i <;> simp only [Program.bind,cell,status,ite_true,Nat.succ_ne_zero,ite_false,
    bne_self_eq_false,Bool.false_or] <;>
    exact .step (.read live) (.step .resolve (.step (.write live) work))

end Mode
end Ecma262.Runtime.ContainerIterators
