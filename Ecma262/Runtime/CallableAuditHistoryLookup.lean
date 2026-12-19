module

public import Ecma262.Runtime.CallableAuditHistoryWrites

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Nested
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {t : Heap} {holder it : ObjectId} {id : EnvId} {slots : FunctionSlots} {args : List Value}
  {outer : FunctionEnv} {name : JSString} {ans : Outcome α} {p : Program α} {a : Property}

/-- Each expression lists only the names it may read and write. Delete
does not trigger the callback on the property it removes. -/
inductive Request where
  | read (name : Key)
  | write (name : Key)

variable {need : Request → Prop} {allowed : ObjectId → Prop}

def Selected (need : Request → Prop) (allowed : ObjectId → Prop) :
    Key → Option Property → Prop
  | key, some ⟨.accessor g s,_,_⟩ =>
    (∀ fn, need (.read key) → g = some fn → allowed fn) ∧
    (∀ fn, need (.write key) → s = some fn → allowed fn)
  | _, _ => True

def Meets (need : Request → Prop) (allowed : ObjectId → Prop) (u : Ordinary) :=
  ∀ k, Selected need allowed k (u.own k)

theorem Meets.later {u w : Ordinary} (covers : Meets need allowed u) (base : Restricts u w) :
    Meets need allowed w := by
  intro k
  cases own : w.own k with
  | none => exact True.intro
  | some prop =>
    rcases prop with ⟨⟨_,_⟩|⟨_,_⟩,_,_⟩
    · exact True.intro
    have old := covers k
    rw [base.callbacks _ _ _ _ _ own] at old
    exact old

def Kind (opts : ScriptSyntax.Options) (c : Cell) :=
  Callable.Kind opts c ∨ ∃ op, c.flavor = .builtin op

theorem Kind.update (kind : Kind opts c) (base : Ordinary) :
    Kind opts {c with base} := kind.imp (fun x => x.update _) (fun x => x)

theorem Kind.methods (live : h.objects i = some c) (kind : Kind opts c) : OrdinaryAt D h i c := by
  rcases kind with yes|⟨_,tag⟩
  · exact .of_kind live yes
  exact .builtin live tag

/-- Inspect even shadowed accessors. A later delete may reveal them. -/
inductive Chain (opts : ScriptSyntax.Options) (h : Heap) (need : Request → Prop)
    (allowed : ObjectId → Prop) : ObjectId → Prop where
  | stop {i : ObjectId} {c : Cell} (live : h.objects i = some c) (kind : Kind opts c) (covers : Meets need allowed c.base)
      (last : c.base.prototype = none) : Chain opts h need allowed i
  | next {i : ObjectId} {c : Cell} {j : ObjectId} (live : h.objects i = some c) (kind : Kind opts c) (covers : Meets need allowed c.base)
      (parent : c.base.prototype = some j) (tail : Chain opts h need allowed j) :
      Chain opts h need allowed i

theorem Chain.later (chain : Chain opts h need allowed i) (move : Move h f) :
    Chain opts f need allowed i := by
  induction chain with
  | stop live kind covers last =>
    obtain ⟨_,hit,base⟩ := move.bases _ _ live
    exact .stop hit (kind.update _) (covers.later base) (base.parent.trans last)
  | next live kind covers link _ ih =>
    obtain ⟨_,hit,base⟩ := move.bases _ _ live
    exact .next hit (kind.update _) (covers.later base) (base.parent.trans link) ih

theorem Chain.receiver (chain : Chain opts h need allowed i) :
    ∃ c, OrdinaryAt D h i c := by
  cases chain with
  | stop live kind | next live kind => exact ⟨_,kind.methods live⟩

theorem Chain.find (chain : Chain opts h need allowed i) (k : Key) :
    ∃ result, Path D h k i result ∧ Selected need allowed k result := by
  induction chain with
  | @stop i c live kind covers last =>
    refine ⟨_,?_,covers k⟩
    cases hit : c.base.own k with
    | some => exact .hit (kind.methods live) hit
    | none => exact .stop (kind.methods live) hit last
  | @next i c j live kind covers parent _ ih =>
    cases own : c.base.own k with
    | some =>
      refine ⟨_,.hit (kind.methods live) own,?_⟩
      rw [← own];exact covers k
    | none =>
      obtain ⟨_,path,check⟩ := ih
      exact ⟨_,.next (kind.methods live) own parent path,check⟩

/-- Safety of actual raw callback invocations at any call site. -/
def Invocable (δ : Dispatch) (h : Heap) (fn : ObjectId) :=
  callable h (some fn) ∧ ∀ recv args f result, Runs δ h (invoke fn (.call recv args)) f result →
    Restored h f ∧ Callable.Published result

theorem Invocable.callback (safe : Invocable δ h fn) : Callback r δ h fn recv args := by
  refine ⟨safe.1,?_⟩
  intro f out run
  have exec := (application_iff safe.1).mp run
  cases out with
  | ok =>
    obtain ⟨after,ok⟩ := safe.2 _ _ _ _ (BufferConstructors.exposed_ok.mp exec)
    exact ⟨after.change,ok⟩
  | error =>
    obtain ⟨_,raw,call,pub⟩ := CollectionAbrupt.expose_error.mp exec
    obtain ⟨move,ok⟩ := safe.2 _ _ _ _ call
    cases raw with
    | returned | fault => contradiction
    | thrown => obtain ⟨rfl,rfl⟩ := pub;exact ⟨move.change,True.intro⟩

theorem Chain.read (chain : Chain opts h need allowed i)
    (calls : ∀ fn, allowed fn → Invocable D h fn) (yes : need (.read k)) (recv : Value) :
    Safe D h (invoke i (.get k recv)) := by
  obtain ⟨result,path,sel⟩ := chain.find (r := r) (host := host) (policy := policy) k
  by_cases clear : readable result
  · exact .exactly (path.get clear _) (.refl _)
  rcases result with _|⟨⟨_,_⟩|⟨_|fn,_⟩,_,_⟩ <;> try exact (clear True.intro).elim
  have cb := calls fn (sel.1 fn yes rfl)
  intro f ans run
  obtain ⟨frame,ok⟩ := cb.2 _ _ _ _ ((getter path cb.1).mp run)
  exact ⟨frame,clean ok⟩

theorem Chain.write (chain : Chain opts h need allowed i)
    (calls : ∀ fn, allowed fn → Invocable D h fn) (yes : need (.write k)) (v : Value)
    {j : ObjectId} (receiver : OrdinaryAt D h j c) :
    Safe D h (invoke i (.set k v (.object j))) := by
  obtain ⟨result,path,sel⟩ := chain.find (r := r) (host := host) (policy := policy) k
  by_cases clear : writableHere result
  · exact Nested.write path clear receiver v
  rcases result with _|⟨⟨_,_⟩|⟨_,_|fn⟩,_,_⟩ <;> try exact (clear True.intro).elim
  have cb := calls fn (sel.2 fn yes rfl)
  intro f ans run
  obtain ⟨result,step,rfl⟩ := (setter path cb.1).mp run
  obtain ⟨frame,ok⟩ := cb.2 _ _ _ _ step
  rcases result with (_|_|_)|_ <;> first | contradiction | exact ⟨frame,True.intro⟩

end Ecma262.Runtime.CallableAudit.Nested
