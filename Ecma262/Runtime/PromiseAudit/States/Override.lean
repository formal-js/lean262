module

public import Ecma262.Runtime.PromiseAudit.States.Then

@[expose] public section

namespace Ecma262.Runtime.PromiseAudit.States
open RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 4096

variable {h f : Heap} {r caller : Realm} {o other bound : ObjectId} {s : PromiseState}
    {opts : ScriptSyntax.Options} {i k j : Nat}

def blank (r : Realm) (i : Nat) (other : ObjectId) : Cell :=
  {base := Ordinary.create (some r.functionProto),flavor := .bound ⟨i+11⟩ (.object other) [],
   callable := true}

def sized (r : Realm) (i : Nat) (other : ObjectId) : Cell :=
  let c := blank r i other
  {c with base := c.base.put lengthKey (metadata (.number (.ofInt 2)))}

def named (r : Realm) (i : Nat) (other : ObjectId) : Cell :=
  let c := sized r i other
  {c with base := c.base.put (key "name") (metadata (.string (lit "bound then")))}

def boundHeap (r : Realm) (h : Heap) (i : Nat) (other bound : ObjectId) :=
  ((h.set bound (blank r i other)).set bound (sized r i other)).set bound (named r i other)

/-- Execute Function.prototype.bind on the installed then function,
including its ordinary length and name property reads and writes. -/
theorem bind (live : Installed r h i) (empty : h.objects bound = none) (other : ObjectId) :
    let f := boundHeap r h i other bound
    Runs (ecmaDispatch caller opts) h (functionBind (.object ⟨i+11⟩) (.object other) []) f
      (.ok (.object bound)) ∧ Extends h f ∧ f.objects bound = some (named r i other) ∧
      (∀ x, x ≠ bound → f.objects x = h.objects x) := by
  intro f
  let fn : ObjectId := ⟨i+11⟩
  let c := builtFunction r (.promiseMethod .thenDo) r.functionProto 2 (lit "then") (lit "then")
  let a := h.set bound (blank r i other)
  let b := a.set bound (sized r i other)
  have here : h.objects fn = some c := live.methods _ _ _ _ (.head _)
  have ne : fn ≠ bound := fun eq => by subst bound; cases here.symm.trans empty
  have first : a.objects fn = some c := (Heap.get_other _ _ _ _ ne).trans here
  have second : b.objects fn = some c := (Heap.get_other _ _ _ _ ne).trans first
  have left : a.objects bound = some (blank r i other) := Heap.get_set _ _ _
  have right : b.objects bound = some (sized r i other) := Heap.get_set _ _ _
  have same (x : ObjectId) (ne : x ≠ bound) : f.objects x = h.objects x := by
    simp only [f,boundHeap,Heap.get_other _ _ _ _ ne]
  refine ⟨?_,⟨?_,fun _ _ eq => eq⟩,Heap.get_set _ _ _,same⟩
  · refine .step (.read here) (.step (.invoke here (body := .done (some r.functionProto)) rfl .done)
      (.step (.read here) (.step (.alloc empty) ?_)))
    refine .step (.invoke first (body := .done (c.base.own lengthKey)) rfl .done) ?_
    refine .step (.invoke first (body := ordinaryGet fn lengthKey (.object fn)) rfl
      (.step (.invoke first (body := .done (c.base.own lengthKey)) rfl .done) .done)) ?_
    refine .step (.invoke left (body := saveChange bound (blank r i other)
      (true,(sized r i other).base)) rfl (.step (.write left) .done)) ?_
    have readName : Runs (ecmaDispatch caller opts) b (ordinaryGet fn (key "name") (.object fn)) b
        (.ok (.string (lit "then"))) := by
      refine .step (.invoke second (body := .done (c.base.own (key "name"))) rfl .done) ?_
      exact .done
    refine .step (.invoke second rfl readName) ?_
    refine .step (.string (by decide)) (.step (.read right) ?_)
    exact .step (.invoke right (body := saveChange bound (sized r i other)
      (true,(named r i other).base)) rfl (.step (.write right) .done)) .done
  · intro x cell present
    exact (same x (fun eq => by subst x; cases present.symm.trans empty)).trans present

theorem keep_install (live : Installed r h i) (cell : h.objects o = some (plain r s)) (d : Cell) :
    Installed r (h.set o d) i := by
  have keep (x : ObjectId) (c : Cell) (found : h.objects x = some c)
      (absent : c.promise = none) : (h.set o d).objects x = some c := by
    by_cases ne : x = o
    · subst x
      cases found.symm.trans cell
      contradiction
    · exact (Heap.get_other _ _ _ _ ne).trans found
  exact ⟨keep _ _ live.ctor rfl,keep _ _ live.proto rfl,
    fun _ _ _ _ mem => keep _ _ (live.methods _ _ _ _ mem) rfl⟩

def custom (r : Realm) (bound : ObjectId) := put (initial r.promiseProto) (key "then") bound

theorem shadow (cell : h.objects o = some (initial r.promiseProto)) (bound : ObjectId) :
    Runs (ecmaDispatch caller opts) h
      (createDataPropertyOrThrow o (key "then") (.object bound))
      (h.set o (custom r bound)) (.ok ()) :=
  .step (.invoke cell (body := saveChange o (initial r.promiseProto)
    (true,(custom r bound).base)) rfl (.step (.write cell) .done)) .done

theorem redirect (cell : h.objects o = some (custom r bound))
    (boundFn : h.objects bound = some (named r i other)) {args : List Value} {out : Outcome Value}
    (body : Runs (ecmaDispatch caller opts) h (call (.object ⟨i+11⟩) (.object other) args) f out) :
    Runs (ecmaDispatch caller opts) h (invokeValue r (.object o) (key "then") args) f out := by
  have readThen : Runs (ecmaDispatch caller opts) h (ordinaryGet o (key "then") (.object o)) h
      (.ok (.object bound)) := by
    refine .step (.invoke cell (body := .done ((custom r bound).base.own (key "then"))) rfl .done) ?_
    exact .done
  refine .step (.invoke cell rfl readThen) ?_
  refine .step (.read boundFn) ?_
  exact (StringInstances.invoke_iff boundFn (δ := ecmaDispatch caller opts) (p := call (.object ⟨i+11⟩) (.object other) args)
    (m := .call (.object o) args) rfl).mpr body

end Ecma262.Runtime.PromiseAudit.States
