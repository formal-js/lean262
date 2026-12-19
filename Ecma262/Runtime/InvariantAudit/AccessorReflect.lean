module

public import Ecma262.Runtime.InvariantAudit.Accessor
public import Ecma262.Runtime.ReflectAuditDispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Accessors
open Invariants
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h mid f : Heap} {P : ObjectId → Prop}
  {o t : ObjectId} {c : Cell} {a b : Ordinary} {r : Realm}
  {k : Key} {p : Property} {d : Descriptor} {recv v : Value}
  {g s : Accessor} {e z : Bool} {seen : Ledger}

open WeakConstructors (Entry wrap enter)
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {fn err : ObjectId} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- An ordinary object can install the same function as a getter and a
setter. Reflect.preventExtensions is an example where the setter can
close the receiver, whereas the getter lacks the required argument. -/
abbrev Prevent (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn (.reflect .preventExtensions) (lit "preventExtensions") 1 false

def closed (c : Cell) : Cell := {c with base := c.base.preventExtensions}

def failure (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

theorem prevent_callable (entry : Prevent r h fn) : callable h (some fn) := by
  obtain ⟨u,found,_,_,yes,_⟩ := entry.live
  exact (callable_some _ _).mpr ⟨u,found,yes⟩

theorem prevent_get (entry : Prevent r h fn) :
    Runs dispatch h (call (.object fn) recv []) f out ↔
      ∃ i, h.objects i = none ∧ f = failure r h i ∧ out = .error (.thrown (.object i)) := by
  rw [entry.call_iff,wrap,GlobalAudit.restored]
  change (∃ m, Runs dispatch (enter h r fn) (exposeThrow r (.raise .typeError)) m out ∧ _) ↔ _
  constructor
  · rintro ⟨_,run,rfl⟩
    cases out with
    | ok =>
      have bad := BufferConstructors.exposed_ok.mp run
      cases bad
    | error err =>
      obtain ⟨u,raw,act,pub⟩ := CollectionAbrupt.expose_error.mp run
      cases act
      obtain ⟨i,free,rfl,rfl⟩ := pub
      exact ⟨i,free,rfl,rfl⟩
  · rintro ⟨i,free,rfl,rfl⟩
    exact ⟨_,Runs.expose_fault r .done (o := i) free,rfl⟩

private theorem prevent_body {ans : Outcome Value} (found : h.objects o = some c)
    (plain : Plain c) (run : Runs dispatch h (Reflect.preventExtensions (.object o)) f ans) :
    f = h.set o (closed c) ∧ ans = .ok (.boolean true) := by
  change Runs _ _ (Program.bind (invoke o .prevent) (fun x => .done (Value.boolean x))) _ _ at run
  obtain ⟨m,res,step,last⟩ := Conventions.steps_iff.mp run
  rw [run_body (prog := saveChange o c (true,c.base.preventExtensions))
    (ecma initial opts host policy) found plain rfl] at step
  obtain ⟨rfl,rfl⟩ := (ArrayInstances.write_iff found c.base.preventExtensions true).mp step
  cases last
  exact ⟨rfl,rfl⟩

theorem prevent_set (entry : Prevent r h fn) (found : h.objects o = some c) (plain : Plain c) :
    Runs dispatch h (call (.object fn) recv [.object o]) f out ↔
      f = h.set o (closed c) ∧ out = .ok (.boolean true) := by
  rw [entry.call_iff,wrap,GlobalAudit.restored]
  change (∃ m, Runs dispatch (enter h r fn)
      (exposeThrow r (Reflect.preventExtensions (.object o))) m out ∧ _) ↔ _
  constructor
  · rintro ⟨_,run,rfl⟩
    cases out with
    | ok =>
      obtain ⟨rfl,eq⟩ := prevent_body (h := enter h r fn) found plain (BufferConstructors.exposed_ok.mp run)
      exact ⟨rfl,eq⟩
    | error err =>
      obtain ⟨_,_,act,_⟩ := CollectionAbrupt.expose_error.mp run
      have := (prevent_body (h := enter h r fn) found plain act).2
      contradiction
  · rintro ⟨rfl,rfl⟩
    refine ⟨(enter h r fn).set o (closed c),Runs.expose_normal r ?_,?_⟩
    · exact .step (.invoke found (body := saveChange o c (true,c.base.preventExtensions))
        (ecma initial opts host policy _ _ _ plain _) (.step (.write found) .done)) .done
    · rfl


theorem entry_kept (entry : Prevent r h fn) (ne : fn ≠ o) (c : Cell) :
    Prevent r (h.set o c) fn := by
  obtain ⟨u,found,ok⟩ := entry.live
  exact ⟨u,(Heap.get_other _ _ _ _ ne).trans found,ok⟩

theorem setter_callback (entry : Prevent r h fn) (found : h.objects o = some c) (plain : Plain c) :
    Callback dispatch h (some fn) recv [.object o] := by
  refine ⟨prevent_callable entry,?_⟩
  rintro _ eq _ _ run
  cases eq
  obtain ⟨rfl,rfl⟩ := (prevent_set entry found plain).mp run
  exact ⟨.edit found .prevent,by simp⟩

theorem getter_callback (entry : Prevent r h fn) : Callback dispatch h (some fn) recv [] := by
  refine ⟨prevent_callable entry,?_⟩
  rintro _ eq _ _ run
  cases eq
  obtain ⟨i,free,rfl,rfl⟩ := (prevent_get entry).mp run
  exact ⟨.alloc free _,by simp⟩

theorem setter_closes (entry : Prevent r h fn) (found : h.objects o = some c) (plain : Plain c)
    (path : Path h k g (some fn) t) :
    Runs dispatch h (invoke t (.set k (.object o) (.object o))) (h.set o (closed c)) (.ok true) := by
  apply (set (ecma initial opts host policy) path).mpr
  exact Runs.bind_normal ((prevent_set (recv := .object o) entry found plain).mpr ⟨rfl,rfl⟩) .done

theorem getter_throws (entry : Prevent r h fn) (free : h.objects err = none)
    (path : Path h k (some fn) s t) :
    Runs dispatch h (invoke t (.get k recv)) (failure r h err) (.error (.thrown (.object err))) :=
  (get (ecma initial opts host policy) path).mpr
    ((prevent_get (recv := recv) entry).mpr ⟨_,free,rfl,rfl⟩)


end Ecma262.Runtime.InvariantAudit.Accessors
