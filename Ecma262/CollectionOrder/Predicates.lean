module

public import Ecma262.CollectionOrder.Walk
public import Ecma262.CollectionOrder.Iterate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
Set.prototype.isDisjointFrom, isSubsetOf and isSupersetOf (44642–44715).
Record precisely which probes passed before the terminating observation.
The iterator branch distinguishes natural exhaustion from early exit with
a successful IteratorClose, including all its heap effects.
-/
namespace Ecma262.CollectionOrder
open Collections CollectionKeys Ecma262.Runtime CollectionKeys.Combine

inductive HasPrefix (p : Context) (expect : Bool) :
    Heap → Nat → List Probe → Heap → Nat → Prop
  | nil : HasPrefix p expect h i [] h i
  | more (read : Seen p h current)
      (hit : next current (.active i) = (some (k,()),.active j))
      (ask : Asked p h m k expect) (rest : HasPrefix p expect m j tests last endPos) :
    HasPrefix p expect h i (⟨current,k,expect⟩::tests) last endPos

/-- The first non-passing Has call is the last effect before a false
result. Exhaustion of the live receiver gives true. -/
def Searched (p : Context) (expect : Bool) (h : Heap) (i : Nat) (f : Heap) (v : Value) :=
  ∃ tests m j current, HasPrefix p expect h i tests m j ∧ Seen p m current ∧
    match next current (.active j) with
    | (none,_) => f = m ∧ v = .boolean true
    | (some (k,_),_) => Asked p m f k (!expect) ∧ v = .boolean false

inductive KeysPrefix (p : Context) (it : IteratorRecord) (expect : Bool) :
    Heap → Events → Heap → Prop
  | nil : KeysPrefix p it expect h [] h
  | more (step : Runs p.δ h (it.takeValue p.r) m (.ok (some k))) (read : Seen p m current)
      (pass : setHas current k = expect) (rest : KeysPrefix p it expect m events last) :
    KeysPrefix p it expect h ((k,current)::events) last

def Pulled (p : Context) (it : IteratorRecord) (expect : Bool) (h f : Heap) (v : Value) :=
  ∃ events m after value current, KeysPrefix p it expect h events m ∧
    Runs p.δ m (it.takeValue p.r) after (.ok value) ∧ Seen p after current ∧
    match value with
    | none => f = after ∧ v = .boolean true
    | some k => setHas current k = (!expect) ∧
        Runs p.δ after (it.close p.r (.ok ())) f (.ok ()) ∧ v = .boolean false

def KeySearch (p : Context) (expect : Bool) (h f : Heap) (v : Value) :=
  ∃ m it copy, Get p h m it copy ∧ Pulled p it expect m f v

variable {p : Context} {h m f : Heap} {v : Value} {n i j : Nat}
    {it : IteratorRecord} {expect : Bool}

theorem HasPrefix.stable {tests : List Probe} {data : SetData}
    (history : HasPrefix p expect h i tests m j) (same : ∀ e ∈ tests, e.current = data) :
    tests.map Probe.key ++ keys (data.drop j) = keys (data.drop i) := by
  induction history with
  | nil => rfl
  | more _ hit _ _ ih =>
    obtain ⟨here,more⟩ := List.forall_mem_cons.mp same
    obtain ⟨n,_,eq,_,tail⟩ := next_hit hit
    cases eq
    rw [List.map_cons,List.cons_append,ih more]
    simp only at here
    subst_vars
    exact tail.symm

theorem KeysPrefix.passing {events : Events} (history : KeysPrefix p it expect h events m) :
    ∀ e ∈ events, setHas e.2 e.1 = expect := by
  induction history with
  | nil => simp
  | more _ _ pass _ ih => exact List.forall_mem_cons.mpr ⟨pass,ih⟩

private theorem flag {b : Bool} (loop : Chain p f v n h (.inl (.flag b))) :
    f = h ∧ v = .boolean b := by
  cases n with
  | zero => cases loop
  | succ =>
    obtain ⟨_,_,done⟩ := loop
    exact ⟨done.1.symm,done.2⟩

private theorem closed (loop : Chain p f v n h (.inl (.closeFalse it))) :
    Runs p.δ h (it.close p.r (.ok ())) f (.ok ()) ∧ v = .boolean false := by
  cases n with
  | zero => cases loop
  | succ =>
    obtain ⟨_,_,_,close,rest⟩ := loop
    obtain ⟨rfl,out⟩ := flag rest
    exact ⟨close,out⟩

private def walkOp (expect : Bool) := if expect then Walk.subset else Walk.disjoint
private def keysOp (expect : Bool) := if expect then Keys.superset else Keys.disjoint

private theorem hasAction (current : SetData) (expect : Bool) (i : Nat) :
    advance (ι := IteratorRecord) current (.walk (walkOp expect) (.active i) []) =
      match next current (.active i) with
      | (none,_) => .returnFlag true
      | (some (k,_),j) => .has k (fun yes =>
          if yes = expect then .walk (walkOp expect) j [] else .flag false) := by
  rcases step : next current (.active i) with ⟨_|⟨k,a⟩,j⟩ <;>
    cases expect <;> simp only [walkOp,advance,step,Bool.false_eq_true,ite_false,ite_true]
  all_goals congr 1; funext yes; cases yes <;> rfl

private theorem hasSearch (loop : Chain p f v n h (.inl (.walk (walkOp expect) (.active i) []))) :
    Searched p expect h i f v := by
  induction n generalizing h i with
  | zero => cases loop
  | succ n ih =>
    obtain ⟨data,read,act⟩ := loop
    simp only [hasAction] at act
    rcases step : next data (.active i) with ⟨_|⟨k,⟨⟩⟩,j⟩ <;> rw [step] at act
    · refine ⟨[],h,i,data,.nil,read,?_⟩
      rw [step]
      exact ⟨act.1.symm,act.2⟩
    obtain ⟨m,yes,ask,rest⟩ := act
    dsimp only at rest
    by_cases ok : yes = expect
    · rw [ite_eq_left ok] at rest
      subst yes
      obtain ⟨_,_,rfl,_⟩ := next_hit step
      obtain ⟨tests,last,pos,current,passed,seen,out⟩ := ih rest
      exact ⟨_,last,pos,current,.more read step ask passed,seen,out⟩
    · rw [ite_eq_right ok] at rest
      obtain ⟨rfl,out⟩ := flag rest
      refine ⟨[],_,i,data,.nil,read,?_⟩
      rw [step]
      have eq : yes = !expect := by cases yes <;> cases expect <;> simp_all
      exact ⟨eq ▸ ask,out⟩

private theorem keysAction (it : IteratorRecord) (current : SetData) (expect : Bool)
    (value : Option Value) :
    afterKey it (keysOp expect) [] current value =
      match value with
      | none => .flag true
      | some k => if setHas current k = expect then .iterate it (keysOp expect) []
                  else .closeFalse it := by
  cases value with
  | none => cases expect <;> rfl
  | some k =>
    cases expect <;> cases result : setHas current k <;> simp [keysOp,afterKey,result]

private theorem pull (loop : Chain p f v n h (.inl (.iterate it (keysOp expect) []))) :
    Pulled p it expect h f v := by
  induction n generalizing h with
  | zero => cases loop
  | succ n ih =>
    obtain ⟨_,_,act⟩ := loop
    simp only [advance,Follow,keysAction] at act
    obtain ⟨m,value,current,step,read,go⟩ := act
    cases value with
    | none => exact ⟨[],_,m,none,current,.nil,step,read,flag go⟩
    | some k =>
      by_cases pass : setHas current k = expect
      · simp only [pass,ite_true] at go
        obtain ⟨events,last,after,value,data,hist,finish,seen,out⟩ := ih go
        exact ⟨_,_,_,_,_,.more step read pass hist,finish,seen,out⟩
      · simp only [pass,ite_false] at go
        have fail : setHas current k = !expect := by
          cases test : setHas current k <;> cases expect <;> simp_all
        exact ⟨[],_,m,some k,current,.nil,step,read,fail,closed go⟩

private theorem keySearch
    (loop : Chain p f v n h (.inr (.getIterator fun it _ => .iterate it (keysOp expect) []))) :
    KeySearch p expect h f v := by
  cases n with
  | zero => cases loop
  | succ =>
    obtain ⟨_,_,_,_,_,got,go⟩ := loop
    exact ⟨_,_,_,got,pull go⟩

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {other : Value}

/-- Equal sizes choose receiver-order Has calls. A smaller other is
consumed in iterator order, with close at the first shared key. -/
theorem disjoint (run : Runs δ h (setCombine r obj .disjoint other) f (.ok v)) :
    ∃ record m initial, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m initial ∧
      (if record.size.ge (size initial) then Searched p false m 0 f v
       else KeySearch p false m f v) := by
  obtain ⟨record,m,xs,n,setup,loop⟩ := begin_loop run
  refine ⟨record,m,xs,setup,?_⟩
  cases branch : record.size.ge (size xs) <;> simp only [start,branch,Bool.false_eq_true,
    ite_false,ite_true] at loop ⊢
  · exact keySearch loop
  · exact hasSearch loop

theorem subset (run : Runs δ h (setCombine r obj .subset other) f (.ok v)) :
    ∃ record m initial, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m initial ∧
      (if record.size.ge (size initial) then Searched p true m 0 f v
       else f = m ∧ v = .boolean false) := by
  obtain ⟨record,m,xs,n,setup,loop⟩ := begin_loop run
  refine ⟨record,m,xs,setup,?_⟩
  cases branch : record.size.ge (size xs) <;> simp only [start,branch,Bool.false_eq_true,
    ite_false,ite_true] at loop ⊢
  · exact flag loop
  · exact hasSearch loop

theorem superset (run : Runs δ h (setCombine r obj .superset other) f (.ok v)) :
    ∃ record m initial, let p : Context := ⟨δ,r,obj,other,record⟩
      Setup p h m initial ∧
      (if record.size.le (size initial) then KeySearch p true m f v
       else f = m ∧ v = .boolean false) := by
  obtain ⟨record,m,xs,n,setup,loop⟩ := begin_loop run
  refine ⟨record,m,xs,setup,?_⟩
  cases branch : record.size.le (size xs) <;> simp only [start,branch,Bool.false_eq_true,
    ite_false,ite_true] at loop ⊢
  · exact flag loop
  · exact keySearch loop

end Ecma262.CollectionOrder
