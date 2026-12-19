module

public import Ecma262.Runtime.RegExpMatchAllAudit.Public

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit
open ReferenceRecords RegExpReplaceAudit PromiseAudit Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h mid f z : Heap} {v recv : Value} {args : List Value}
    {obj fn m : ObjectId} {c latest : Cell} {it : RegExpIterator} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def Finished (h : Heap) (obj : ObjectId) :=
  ∃ c it, h.objects obj = some c ∧ c.regExpIterator = some it ∧ it.done = true

theorem Finished.inert (endState : Finished h obj)
    (code : Code r h fn (.regExpMethod .iteratorNext)) :
    Runs dispatch h (call (.object fn) (.object obj) args) f out ↔
      emit r .undefined true h f out := by
  obtain ⟨_,_,found,slot,done⟩ := endState
  cases out with
  | ok v =>
    rw [next_ok code found slot,step,ite_eq_left done]
    constructor
    · rintro ⟨_,⟨_,free,rfl,eq⟩,rfl⟩
      exact ⟨_,free,rfl,eq⟩
    · rintro ⟨id,free,rfl,eq⟩
      exact ⟨_,⟨id,free,rfl,eq⟩,rfl⟩
  | error e =>
    rw [next_public code,ArrayPublic.observe]
    have here : (WeakConstructors.enter h r fn).objects obj = some _ := found
    simp only [next,object_at here,slot,step,ite_eq_left done]
    exact ⟨fun ⟨_,_,_,bad,_⟩ => (emit.never bad).elim,fun bad => (emit.never bad).elim⟩

/-- An arbitrary number of further public next calls, with arbitrary
arguments, performs no matching, and each result is a distinct fresh
ordinary object. No space assumption is needed in the forward direction. -/
def Calls (δ : Dispatch) (fn obj : ObjectId) : List (List Value × Outcome Value) → Heap → Heap → Prop
  | [],h,f => f = h
  | (args,out)::rest,h,f => ∃ mid, Runs δ h (call (.object fn) (.object obj) args) mid out ∧
      Calls δ fn obj rest mid f

def EmptyResults (r : Realm) : List (List Value × Outcome Value) → Heap → Heap → Prop
  | [],h,f => f = h
  | (_,out)::rest,h,f => ∃ mid, emit r .undefined true h mid out ∧ EmptyResults r rest mid f

theorem Finished.iterate (endState : Finished h obj)
    (code : Code r h fn (.regExpMethod .iteratorNext)) (xs : List (List Value × Outcome Value)) :
    Calls dispatch fn obj xs h f ↔ EmptyResults r xs h f := by
  induction xs generalizing h with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨args,out⟩ := head
    rw [Calls,EmptyResults]
    apply exists_congr
    intro mid
    rw [endState.inert code]
    apply and_congr_right
    intro output
    obtain ⟨_,_,found,slot,done⟩ := endState
    obtain ⟨_,seen,tag,realm,callable⟩ := code.live
    exact ih ⟨_,_,output.preserve found,slot,done⟩ ⟨_,output.preserve seen,tag,realm,callable⟩

/-- A null result or a non-global match marks the *current* cell done
before publishing the result. In particular, changes to public properties
of the iterator during exec survive. -/
theorem stop {matched : Option ObjectId}
    (active : it.done = false)
    (ran : execute dispatch r it.matcher it.string h mid (.ok matched))
    (stops : matched = none ∨ it.global = false)
    (found : mid.objects obj = some latest)
    (output : emit r ((matched.map Value.object).getD .undefined) matched.isNone
      (mid.set obj (finish latest it)) f out) :
    step dispatch r obj it h f out ∧ f.objects obj = some (finish latest it) ∧ Finished f obj := by
  have same := output.preserve (Heap.get_set mid obj (finish latest it))
  refine ⟨(step_cases active).mpr ?_,same,_,_,same,rfl,rfl⟩
  cases matched with
  | none => exact .inr (.inl ⟨_,_,ran,found,output⟩)
  | some m =>
    obtain global := stops.resolve_left (by simp)
    refine .inr (.inr ⟨_,_,ran,?_⟩)
    simp only [global,Bool.false_eq_true,ite_false]
    exact ⟨_,found,output⟩

/-- A nested next may have already ended this iteration during the
exec call, match getter or index update. The outer invocation still
returns its match but must not write back its older [[Done]] = false. -/
theorem reentered (active : it.done = false) (global : it.global = true)
    (ran : execute dispatch r it.matcher it.string h mid (.ok (some m)))
    (observed : observeMatch dispatch r it m mid z (.ok ()))
    (already : Finished z obj) (output : emit r (.object m) false z f out) :
    step dispatch r obj it h f out ∧ Finished f obj := by
  obtain ⟨_,_,found,slot,closed⟩ := already
  refine ⟨(step_cases active).mpr (.inr (.inr ⟨_,_,ran,?_⟩)),_,_,output.preserve found,slot,closed⟩
  rw [ite_eq_left global]
  exact .inl ⟨_,(),observed,output⟩

end Ecma262.Runtime.RegExpMatchAllAudit
