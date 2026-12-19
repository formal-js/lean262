module

public import Ecma262.CollectionOrder.Loop
public import Ecma262.CollectionOrder.Cursor
public import Ecma262.CollectionOrder.Keys

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionOrder
open Collections CollectionKeys Ecma262.Runtime CollectionKeys.Combine

/-- Callback effects are threaded through the heaps even though the keys
tested by difference come exclusively from its private snapshot. -/
inductive Calls (p : Context) : Heap → List (Value × Bool) → Heap → Prop
  | nil : Calls p h [] h
  | more (ask : Asked p h m k yes) (later : Calls p m tests last) :
    Calls p h ((k,yes)::tests) last

def kept (tests : List (Value × Bool)) : List Value :=
  tests.filterMap fun e => if e.2 then none else some e.1


section
variable {p : Context} {h f last : Heap} {v : Value} {i n : Nat} {data : SetData}
theorem difference_walk {before : List Value}
    (loop : Chain p f v n h (.inl (.walk .difference (.active i) data)))
    (ok : Valid data) (eq : keys data = before ++ keys (data.drop i)) :
    ∃ tests m xs, Calls p h tests m ∧ Created p m f v xs ∧
      tests.map Prod.fst = keys (data.drop i) ∧ keys xs = before ++ kept tests := by
  induction n generalizing h data i before with
  | zero => cases loop
  | succ n ih =>
    obtain ⟨current,read,act⟩ := loop
    rcases step : next data (.active i) with ⟨_|⟨k,⟨⟩⟩,j⟩ <;> simp only [advance,step,Follow] at act
    · refine ⟨[],h,data,.nil,act,(next_end step).symm,?_⟩
      rw [next_end step] at eq
      exact eq
    · obtain ⟨pos,_,rfl,slot,tail⟩ := next_hit step
      obtain ⟨m,yes,ask,go⟩ := act
      rw [tail] at eq
      obtain ⟨valid,dropEq,newEq⟩ := visit ok slot eq yes
      obtain ⟨ts,b,ys,more,done,order,out⟩ := ih go valid newEq
      refine ⟨(k,yes)::ts,b,ys,.more ask more,done,?_,?_⟩
      · rw [tail,List.map_cons,order]
        unfold removeIf at dropEq
        rw [dropEq]
      · cases yes <;> simpa [kept] using out

end

structure Probe where
  current : SetData
  key : Value
  yes : Bool

/-- Intersection follows the receiver in each new heap, retaining just the
cursor across calls. Even the final observation is made in the post-call heap. -/
inductive Traversed (p : Context) : Heap → Nat → List Probe → Heap → SetData → Prop
  | done (read : Seen p h current) (stop : next current (.active i) = (none,j)) :
    Traversed p h i [] h current
  | more (read : Seen p h current) (hit : next current (.active i) = (some (k,()),.active j))
      (ask : Asked p h m k yes) (later : Traversed p m j tests last final) :
    Traversed p h i (⟨current,k,yes⟩::tests) last final

variable {p : Context} {h f last : Heap} {v : Value} {i n : Nat} {data : SetData}

def positive (tests : List Probe) : List Value :=
  tests.filterMap fun e => if e.yes then some (canon e.key) else none

theorem intersection_walk
    (loop : Chain p f v n h (.inl (.walk .intersection (.active i) data))) :
    ∃ tests m final xs, Traversed p h i tests m final ∧ Created p m f v xs ∧
      keys xs = extend (keys data) (positive tests) := by
  induction n generalizing h data i with
  | zero => cases loop
  | succ n ih =>
    obtain ⟨current,read,act⟩ := loop
    rcases step : next current (.active i) with ⟨_|⟨k,⟨⟩⟩,j⟩ <;> simp only [advance,step,Follow] at act
    · exact ⟨[],h,current,data,.done read step,act,(extend_nil _).symm⟩
    · obtain ⟨pos,_,rfl,_⟩ := next_hit step
      obtain ⟨m,yes,ask,go⟩ := act
      obtain ⟨ts,b,after,ys,more,done,out⟩ := ih go
      refine ⟨_,b,after,ys,.more read step ask more,done,?_⟩
      cases yes <;> simpa [positive,extend_step] using out

theorem Traversed.stable {tests : List Probe} (walk : Traversed p h i tests last data)
    (same : ∀ e ∈ tests, e.current = data) :
    tests.map Probe.key = keys (data.drop i) := by
  induction walk with
  | done _ stop => exact (next_end stop).symm
  | more read hit ask later ih =>
    obtain ⟨here,more⟩ := List.forall_mem_cons.mp same
    obtain ⟨n,_,eq,_,tail⟩ := next_hit hit
    cases eq
    rw [List.map_cons,ih more]
    simp only at here
    subst_vars
    exact tail.symm

theorem distinct {l : List Value} (ok : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    have unchanged : l.filter (fun b => !(b == k)) = l := by
      apply List.filter_eq_self.mpr
      intro b mem
      have ne : b ≠ k := fun eq => fresh (eq ▸ mem)
      simp [ne]
    rw [List.eraseDups_cons,unchanged,ih tail]

private theorem positive_filter {tests : List Probe} {member : Value → Bool}
    (canonical : ∀ e ∈ tests, canon e.key = e.key)
    (agree : ∀ e ∈ tests, e.yes = member e.key) :
    positive tests = (tests.map Probe.key).filter member := by
  induction tests with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp canonical
    obtain ⟨yes,more⟩ := List.forall_mem_cons.mp agree
    specialize ih tail more
    cases m : member e.key <;>
      simp [positive,head,yes,m] at ih ⊢ <;> exact ih

/-- For ordinary membership answers and a stable receiver the Has branch
of intersection is precisely the receiver-order filter. -/
theorem Traversed.filtered {tests : List Probe} {member : Value → Bool}
    (walk : Traversed p h 0 tests last data) (ok : Valid data)
    (same : ∀ e ∈ tests, e.current = data)
    (agree : ∀ e ∈ tests, e.yes = member e.key) :
    (positive tests).eraseDups = (keys data).filter member := by
  have order : tests.map Probe.key = keys data := walk.stable same
  have canonKeys : ∀ e ∈ tests, canon e.key = e.key := by
    intro e mem
    apply ok.canonical
    rw [← order]
    exact List.mem_map_of_mem mem
  rw [positive_filter canonKeys agree,order]
  exact distinct (ok.unique.sublist List.filter_sublist)

/-- Difference applies the complement filter to the *original* order.
There is no receiver stability assumption on these calls. -/
theorem kept_filter {tests : List (Value × Bool)} {member : Value → Bool}
    (agree : ∀ e ∈ tests, e.2 = member e.1) :
    kept tests = (tests.map Prod.fst).filter fun k => !member k := by
  induction tests with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨yes,more⟩ := List.forall_mem_cons.mp agree
    specialize ih more
    cases m : member e.1 <;> simp [kept,yes,m] at ih ⊢ <;> exact ih

end Ecma262.CollectionOrder
