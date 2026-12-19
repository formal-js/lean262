module

public import Ecma262.CollectionOrder.Loop
public import Ecma262.CollectionOrder.Keys

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionOrder
open Collections CollectionKeys Ecma262.Runtime CollectionKeys.Combine

/-- Each pair records the key and the [[SetData]] seen *after* the
corresponding IteratorStepValue execution. Includes the final done step,
which can itself run user code and change the heap. -/
inductive Stream (p : Context) (it : IteratorRecord) : Heap → Events → Heap → Prop
  | done (step : Runs p.δ h (it.takeValue p.r) last (.ok none)) :
    Stream p it h [] last
  | more (step : Runs p.δ h (it.takeValue p.r) m (.ok (some k))) (read : Seen p m current)
      (later : Stream p it m rest last) : Stream p it h ((k,current)::rest) last

/-- GetIteratorFromMethod precedes this copy. In difference the actual
result starts instead with the earlier, pre-iterator copy. -/
def Iteration (p : Context) (it : IteratorRecord) (h : Heap) (copy : SetData) (events : Events) (last : Heap) :=
  ∃ m, Get p h m it copy ∧ Stream p it m events last

variable {p : Context} {h f : Heap} {v : Value} {n : Nat} {data : SetData}
    {it : IteratorRecord} {op : Keys}

def creates : Keys → Prop
  | .disjoint | .superset => False
  | _ => True

private theorem ended (method : creates op) (it : IteratorRecord) (data current : SetData) :
    afterKey it op data current none = .newSet data := by
  cases op <;> first | rfl | cases method

private theorem yielded (method : creates op) (it : IteratorRecord) (data current : SetData)
    (k : Value) : ∃ ys, afterKey it op data current (some k) = .iterate it op ys := by
  cases op <;> first | exact ⟨_,rfl⟩ | cases method

theorem iterate (method : creates op)
    (loop : Chain p f v n h (.inl (.iterate it op data))) :
    ∃ events m result, Stream p it h events m ∧ Created p m f v result ∧
      Yields it op data events result := by
  induction n generalizing h data with
  | zero => cases loop
  | succ n ih =>
    obtain ⟨_,_,act⟩ := loop
    simp only [advance,Follow] at act
    obtain ⟨m,step,current,run,read,go⟩ := act
    cases step with
    | none =>
      rw [ended method] at go
      cases n with
      | zero => cases go
      | succ =>
        obtain ⟨_,_,made⟩ := go
        exact ⟨[],m,data,.done run,made,.nil⟩
    | some k =>
      obtain ⟨ys,eq⟩ := yielded method it data current k
      rw [eq] at go
      obtain ⟨events,last,result,stream,made,hist⟩ := ih go
      exact ⟨_,last,result,.more run read stream,made,.more eq hist⟩

theorem iterator_order (method : creates op) {base : SetData → SetData}
    (loop : Chain p f v n h (.inr (.getIterator fun it copy => .iterate it op (base copy)))) :
    ∃ it copy events m result, Iteration p it h copy events m ∧ Created p m f v result ∧
      Yields it op (base copy) events result := by
  cases n with
  | zero => cases loop
  | succ =>
    obtain ⟨_,_,_,it,copy,got,go⟩ := loop
    obtain ⟨events,m,result,stream,made,hist⟩ := iterate method go
    exact ⟨it,_,_,_,_,⟨_,got,stream⟩,made,hist⟩

end Ecma262.CollectionOrder
