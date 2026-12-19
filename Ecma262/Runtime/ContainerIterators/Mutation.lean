module

public import Ecma262.Runtime.ContainerIterators.Step

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ContainerIterators
open Collections
open StandardConstructors.Generic (pushed lift)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

inductive Edit (α : Type) where
  | clear
  | delete (key : Value)
  | insert (key : Value) (v : α)

def Edit.apply (xs : Entries α) : Edit α → Entries α
  | .clear => Collections.clear xs
  | .delete k => (Collections.delete k xs).2
  | .insert k v => put k v xs

def Edit.answer (o : ObjectId) (xs : Entries α) : Edit α → Value
  | .clear => .undefined
  | .delete k => .boolean (Collections.delete k xs).1
  | .insert .. => .object o

namespace Mode

def applyCode : Mode α → Edit α → Builtin
  | .map _, .clear => .map .clear
  | .map _, .delete _ => .map .delete
  | .map _, .insert .. => .map .set
  | .set _, .clear => .set .clear
  | .set _, .delete _ => .set .delete
  | .set _, .insert .. => .set .add

def arguments : Mode α → Edit α → List Value
  | _, .clear => []
  | _, .delete k => [k]
  | .map _, .insert k v => [k,v]
  | .set _, .insert k _ => [k]

def writeData : Mode α → Cell → Entries α → Cell
  | .map _, c, xs => {c with mapStorage := some (.load xs)}
  | .set _, c, xs => {c with setStorage := some (.load xs)}

theorem readAfter (q : Mode α) (c : Cell) (xs : Entries α) : q.slot (q.writeData c xs) = some xs := by
  cases q <;> rfl

variable {q : Mode α} {h : Heap} {o g fn ins next id pairId : ObjectId} {c : Cell}
    {xs : Entries α} {i : Nat} {r caller owner other nextRealm : Realm}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- A public mutation changes the collection in place. No assumption
about the collection contents is stored in the suspended iterator. -/
theorem edit (cmd : Edit α) (method : Installed h fn owner (q.applyCode cmd))
    (found : h.objects o = some c) (data : q.slot c = some xs) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) (q.arguments cmd))
      (h.set o (q.writeData c (cmd.apply xs))) (.ok (cmd.answer o xs)) := by
  obtain ⟨m,live,realm,op,ok⟩ := method.live
  refine lift (final := (pushed owner h fn).set o (q.writeData c (cmd.apply xs))) live realm op ok ?_
  have seen : (pushed owner h fn).objects o = some c := found
  cases q <;> cases cmd <;> refine .step (.read seen) ?_ <;>
    simp only [slot] at data <;> simp only [Program.bind,data,CollectionKeys.set_add] <;>
    exact .step (.read seen) (.step (.write seen) .done)

private theorem after_clear (xs : Entries α) (k : Value) (v : α) (i : Nat) (bound : i ≤ xs.length) :
    Collections.next (put k v (clear xs)) (.active i) =
      (some (canon k,v),.active (xs.length+1)) := by
  have eq : put k v (clear xs) = List.replicate xs.length none ++ [some (canon k,v)] := by
    clear bound
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,List.replicate_succ,List.cons_append]
      exact congrArg (List.cons none) ih
  rw [eq,Collections.next,cursor]
  have live : ClosureIterators.firstLive i
      ((List.replicate xs.length none ++ [some (canon k,v)]).drop i) =
      some (canon k,v,xs.length+1) := by
    apply (ClosureIterators.firstLive_spec ..).mpr
    refine ⟨xs.length-i,[],?_,by omega⟩
    rw [List.drop_append_of_le_length (by simpa using bound),List.drop_replicate]
  rw [live]

theorem keepMethod {op : Builtin} (meth : Installed h fn owner op)
    (sep : fn ≠ o) (updated : Cell) : Installed (h.set o updated) fn owner op := by
  obtain ⟨c,live,rest⟩ := meth.live
  exact ⟨c,(h.get_other _ _ _ sep).trans live,rest⟩

/-- An entire clear/insert/resume sequence, with an arbitrary number
of old entries. Reinsertion appends after all old tombstones and can
therefore yield a key even when it was yielded before clear. -/
theorem repopulate (active : q.Active r h o g i) (found : h.objects o = some c) (data : q.slot c = some xs)
    (bound : i ≤ xs.length) (k : Value) (v : α)
    (clearFn : Installed h fn owner (q.applyCode .clear))
    (addFn : Installed h ins other (q.applyCode (.insert k v)))
    (nextFn : Installed h next nextRealm q.successor) (apart : ins ≠ o) (sep : next ≠ o)
    (free : Available h id pairId (q.item (canon k) v)) :
    let d := ecmaDispatch caller opts host policy
    ∃ a b f, Runs d h (call (.object fn) (.object o) []) a (.ok .undefined) ∧
      Runs d a (call (.object ins) (.object o) (q.arguments (.insert k v))) b (.ok (.object o)) ∧
      Runs d b (call (.object next) (.object g) []) f (.ok (.object id)) ∧
      q.Active r f o g (xs.length+1) ∧
      f.objects id = some (Enumeration.hasDone r (value pairId (q.item (canon k) v)) false) ∧
      Representation r f pairId (q.item (canon k) v) := by
  intro d
  let blank := q.writeData c (clear xs)
  let a := h.set o blank
  let last := q.writeData blank (put k v (clear xs))
  let b := a.set o last
  have active' : q.Active r b o g i := (active.mutate blank).mutate last
  have add := keepMethod addFn apart blank
  have next' : Installed b next nextRealm q.successor :=
    keepMethod (keepMethod nextFn sep blank) sep last
  have still {z : ObjectId} (empty : h.objects z = none) : b.objects z = none := by
    have neq := (decidedFresh empty found).symm
    exact (a.get_other _ _ _ neq).trans ((h.get_other _ _ _ neq).trans empty)
  have room : Available b id pairId (q.item (canon k) v) := by
    refine ⟨still free.1,?_,free.2.2⟩
    have original := free.2.1
    cases eq : q.item (canon k) v with
    | item => trivial
    | array => rw [eq] at original; exact still original
  obtain ⟨f,step,more,read,valid,_⟩ := advance (caller := caller) (opts := opts) (host := host)
    (policy := policy) next' active' (a.get_set _ _) (q.readAfter _ _) (after_clear xs k v i bound) room []
  have empty : q.arguments .clear = [] := by cases q <;> rfl
  refine ⟨a,b,f,?_,?_,step,more,read,valid⟩
  · rw [← empty]; exact edit .clear clearFn found data
  · exact edit (.insert k v) add (h.get_set _ _) (q.readAfter _ _)

end Mode
end Ecma262.Runtime.ContainerIterators
