import Ecma262.Runtime.AsyncGeneratorAudit
import Checks.RealmLayout

namespace Checks.AsyncGeneratorAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.AsyncGeneratorAudit
open Ecma262.Runtime.PromiseAudit (Installed create_closure close closed closure_entry install_layout)
open Ecma262.Runtime.PromiseAudit.States (Extends Spent plain capAt vacant factory finish)
open Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Checks.RealmLayout (empty)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {h : Heap} {k : Nat}

private def beginDrain : GeneratorSlots := {asynchronous := true, state := .drainingQueue}
private def generator (r : Realm) (slot : GeneratorSlots) : Cell :=
  {base := Ordinary.create (some (r.generatorProto true)), generatorSlots := some slot}

private theorem install (p : Policies) :
    let r := realm p
    ∃ t : State, Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Installed r t.heap 129 ∧ Clear t ∧ vacant t.heap 0 := by
  intro r
  have fresh : Clear ⟨empty,129⟩ := fun _ _ => rfl
  obtain ⟨t,pass,_,ran,live⟩ := install_layout p 0 (Nat.le_refl _) rfl rfl fresh
  exact ⟨t,ran,live,checkAll_clear _ _ _ _ fresh pass,fun id _ => by rw [PromiseAudit.frame pass]; rfl⟩

private theorem succ (clear : Clear ⟨h,k⟩) (c : Cell) :
    Clear ⟨h.set ⟨k⟩ c,k+1⟩ := by
  intro x high
  have off : x ≠ ⟨k⟩ := by rintro rfl; simp at high; omega
  exact (Heap.get_other _ _ _ _ off).trans (clear x (Nat.le_trans (Nat.le_succ _) high))

/-- Starting with a real installation and a generator in a drain, create
the throwing getter closure, reenter via return and drain the new request.
The rejection reason may itself be an object or undefined. -/
theorem accessor (p : Policies) (caller : Realm) (reason : Value) :
    let r := realm p
    let d := ecmaDispatch caller
    ∃ (t : State) (made before queued last : Heap) (g fn arg : ObjectId),
      let cap := capAt (t.next+3)
      Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Runs d t.heap (createPromiseClosure r (.thunk reason true) 0) made (.ok fn) ∧
      before = (made.set arg (raising r fn)).set g (generator r beginDrain) ∧
      Runs d before (asyncGeneratorMethod r .returnValue (.object g) (.object arg))
        queued (.ok (.object cap.promise)) ∧
      Runs d queued (asyncGeneratorDrainQueue r g) last (.ok ()) ∧
      last.objects cap.promise = some (plain r (.rejected reason)) ∧
      Spent last ⟨1⟩ ∧ last.rejectionEvents = queued.rejectionEvents ++ [(cap.promise,false)] ∧
      last.promiseJobs = before.promiseJobs ∧
      ∃ cell, At last g cell {beginDrain with state := .completed} := by
  intro r d
  obtain ⟨t,ran,live,clear,free⟩ := install p
  let fn : ObjectId := ⟨t.next⟩
  let arg : ObjectId := ⟨t.next+1⟩
  let g : ObjectId := ⟨t.next+2⟩
  let made := close t.heap r fn (.thunk reason true) 0
  let added := made.set arg (raising r fn)
  let body := generator r beginDrain
  let before := added.set g body
  have fresh : t.heap.objects fn = none := clear _ (Nat.le_refl _)
  have ready : Clear ⟨made,t.next+1⟩ := clear.advance _ _ _ _
  have next : Clear ⟨added,t.next+2⟩ := succ ready _
  have ex : Extends made before :=
    (Extends.add (ready arg (Nat.le_refl _)) _).trans (Extends.add (next g (Nat.le_refl _)) _)
  have installed : Installed r before 129 :=
    ((Extends.closure fresh _ _ _).trans ex).installed live
  have atG : At before g body beginDrain := ⟨Heap.get_set ..,rfl⟩
  have value : before.objects arg = some (raising r fn) :=
    (Heap.get_other _ _ _ _ (by simp [arg,g])).trans (Heap.get_set ..)
  have code : PromiseAudit.Code r before fn (.promiseClosure (.thunk reason true)) :=
    ex.thenCode (closure_entry (closed ..)).code
  obtain ⟨entered,last,result⟩ := reentry_return (initial := caller) (opts := {})
    atG rfl rfl rfl rfl installed (succ next _) (j := 0) free value code (by simp [fn,g])
  exact ⟨t,made,before,_,last,g,fn,arg,ran,create_closure _ _ _ fresh,rfl,entered,result⟩

private theorem update_preserves {base start m : Heap} {g : ObjectId} {c : Cell}
    (blank : base.objects g = none) (one : Extends base start) (two : Extends start m) :
    Extends base (m.set g c) := by
  refine ⟨?_,fun i v seen => two.2 i v (one.2 i v seen)⟩
  intro obj cell seen
  have ne : obj ≠ g := by rintro rfl; rw [blank] at seen; contradiction
  exact (Heap.get_other m g obj c ne).trans (two.1 _ _ (one.1 _ _ seen))

private theorem keep_free {base : Heap} {g : ObjectId} {c : Cell}
    (small : g.id < k) (clear : Clear ⟨base,k⟩) : Clear ⟨base.set g c,k⟩ := by
  intro obj high
  have ne : obj ≠ g := by intro eq; rw [eq] at high; exact (Nat.not_le_of_gt small) high
  exact (Heap.get_other base g obj c ne).trans (clear _ high)

private theorem ordered {r : Realm} {two : Heap} (caller : Realm) (op : GeneratorMethod)
    (v : Value) (n : Nat) (live : Installed r two 129) (clear₂ : Clear ⟨two,n+8⟩)
    (free₂ : vacant two 4)
    (inputLive : two.objects (capAt n).promise = some (PromiseAudit.initial r.promiseProto))
    (firstLive : two.objects (capAt (n+4)).promise = some (PromiseAudit.initial r.promiseProto)) :
    let d := ecmaDispatch caller
    ∃ queued last : Heap,
      let input := capAt n
      let first := capAt (n+4)
      let second := capAt (n+8+1)
      let g : ObjectId := ⟨n+8⟩
      let a : GeneratorRequest := ⟨.returnValue,.object input.promise,first⟩
      let b : GeneratorRequest := ⟨op,v,second⟩
      let before := two.set g (generator r {beginDrain with queue := [a]})
      Runs d before (asyncGeneratorMethod r op (.object g) v) queued (.ok (.object second.promise)) ∧
      Runs d queued (asyncGeneratorDrainQueue r g) last (.ok ()) ∧
      last.promiseJobs = before.promiseJobs ∧
      last.objects input.promise = some (listening r ⟨n+8+1+4⟩ ⟨n+8+1+4+1⟩) ∧
      last.objects first.promise = some (PromiseAudit.initial r.promiseProto) ∧
      last.objects second.promise = some (PromiseAudit.initial r.promiseProto) ∧
      ∃ cell, At last g cell {beginDrain with queue := [a,b]} := by
  intro d
  let input := capAt n
  let first := capAt (n+4)
  let second := capAt (n+8+1)
  let g : ObjectId := ⟨n+8⟩
  let a : GeneratorRequest := ⟨.returnValue,.object input.promise,first⟩
  let old := {beginDrain with queue := [a]}
  let body := generator r old
  let before := two.set g body
  let queued := reentered r before g body old op v (n+8+1) 4
  have blank : two.objects g = none := clear₂ _ (Nat.le_refl _)
  have e₃ : Extends two before := Extends.add blank body
  have installed := e₃.installed live
  have atG : At before g body old := ⟨Heap.get_set ..,rfl⟩
  obtain ⟨request,secondLive,_,_,same,slot⟩ := reentry (initial := caller) (opts := {})
    atG rfl rfl (.inl rfl) installed (succ clear₂ body) (j := 4) free₂ op v
  obtain ⟨_,e₄,_,_,_,clear₄,_⟩ := factory (caller := caller) (opts := {}) installed
    (succ clear₂ body) (j := 4) free₂
  have preserve : Extends two queued := update_preserves blank e₃ e₄
  have fresh : Clear ⟨queued,n+8+1+4⟩ := keep_free (g := g) (by change n+8 < n+8+1+4; omega) clear₄
  have freeY : queued.objects ⟨n+8+1+4⟩ = none := fresh _ (Nat.le_refl _)
  have freeN : queued.objects ⟨n+8+1+4+1⟩ = none := fresh _ (Nat.le_succ _)
  obtain ⟨drain,preserved,found,_,_,jobs,_⟩ := pending_return (initial := caller) (opts := {})
    slot rfl (p := input.promise) (cap := first) (q := [⟨op,v,second⟩]) rfl (preserve.installed live)
      (preserve.1 _ _ inputLive) freeY freeN (by simp)
  let beforeSet := both queued r g ⟨n+8+1+4⟩ ⟨n+8+1+4+1⟩
  let last := registered r queued g input.promise ⟨n+8+1+4⟩ ⟨n+8+1+4+1⟩
  refine ⟨queued,last,request,drain,jobs.trans same,found,?_,?_,_,preserved⟩
  · have ne : first.promise ≠ input.promise := by simp [first,input,capAt]
    exact (Heap.get_other beforeSet _ _ (listening r ⟨n+8+1+4⟩ ⟨n+8+1+4+1⟩) ne).trans (both_preserve (r:=r) (g:=g) freeY freeN (preserve.1 _ _ firstLive))
  · have ne : second.promise ≠ input.promise := by simp [second,input,capAt]; omega
    exact (Heap.get_other beforeSet _ _ (listening r ⟨n+8+1+4⟩ ⟨n+8+1+4+1⟩) ne).trans (both_preserve (r:=r) (g:=g) freeY freeN secondLive)

/-- A return waiting on a pending promise stays ahead of a reentrant
request of any kind. All three promises and their resolving functions
are allocated by the runtime, starting with an empty object store. -/
theorem pending_first (p : Policies) (caller : Realm) (op : GeneratorMethod) (v : Value) :
    let r := realm p
    let d := ecmaDispatch caller
    ∃ (t : State) (one two queued last : Heap),
      let input := capAt t.next
      let first := capAt (t.next+4)
      let second := capAt (t.next+9)
      let g : ObjectId := ⟨t.next+8⟩
      let a : GeneratorRequest := ⟨.returnValue,.object input.promise,first⟩
      let b : GeneratorRequest := ⟨op,v,second⟩
      let before := two.set g (generator r {beginDrain with queue := [a]})
      Runs (stageDispatch r) empty (installPromise r) t.heap (.ok ()) ∧
      Runs d t.heap (newIntrinsicCapability r) one (.ok input) ∧
      Runs d one (newIntrinsicCapability r) two (.ok first) ∧
      Runs d before (asyncGeneratorMethod r op (.object g) v) queued (.ok (.object second.promise)) ∧
      Runs d queued (asyncGeneratorDrainQueue r g) last (.ok ()) ∧
      last.promiseJobs = before.promiseJobs ∧
      last.objects input.promise = some (listening r ⟨t.next+13⟩ ⟨t.next+14⟩) ∧
      last.objects first.promise = some (PromiseAudit.initial r.promiseProto) ∧
      last.objects second.promise = some (PromiseAudit.initial r.promiseProto) ∧
      ∃ cell, At last g cell {beginDrain with queue := [a,b]} := by
  intro r d
  obtain ⟨t,ran,live,clear,free⟩ := install p
  obtain ⟨makeOne,e₁,inputLive,_,_,clear₁,free₁,_⟩ :=
    factory (caller := caller) (opts := {}) live clear free
  obtain ⟨makeTwo,e₂,firstLive,_,_,clear₂,free₂,_⟩ :=
    factory (caller := caller) (opts := {}) (e₁.installed live) clear₁ free₁
  obtain ⟨queued,last,request,tail⟩ :=
    ordered caller op v t.next (e₂.installed (e₁.installed live)) clear₂ free₂
      (e₂.1 _ _ inputLive) firstLive
  exact ⟨t,_,_,queued,last,ran,makeOne,makeTwo,request,tail⟩


end Checks.AsyncGeneratorAudit
