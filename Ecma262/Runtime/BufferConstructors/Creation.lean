module

public import Ecma262.Runtime.BufferConstructors.Shared
public import Ecma262.Runtime.BufferConstructors.Dispatch
public import Ecma262.Runtime.Sharing.Fallback
public import Ecma262.Runtime.GlobalAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.BufferConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Sharing
open WeakConstructors (enter wrap)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p nt : ObjectId}
  {c : Cell} {b : BufferSlots} {n cap i d : Nat} {limit : Option Nat}
variable {args : List Value} {shared : Bool} {access : SharedAccess}
  {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def allocate (r : Realm) (shared : Bool) (nt : ObjectId) (n : Nat) (limit : Option Nat) :=
  if shared then allocateSharedArrayBuffer r nt n limit else allocateArrayBuffer r nt n limit

theorem exceeds (r : Realm) (shared : Bool) (nt : ObjectId) (bad : cap < n) :
    allocate r shared nt n (some cap) = .raise .rangeError := by
  cases shared <;> simp only [allocate,Bool.false_eq_true,ite_false,ite_true,allocateArrayBuffer,
    allocateSharedArrayBuffer,Option.any_some,decide_eq_true_eq,show n > cap from bad] <;> rfl

def maximum (r : Realm) (v : Value) : Program (Option Nat) := do
  if v = .undefined then return none
  return some (← interpret (toIndex r.options v))

theorem object_option (r : Realm) (o : ObjectId) :
    getArrayBufferMaxByteLengthOption r (.object o) =
      Program.bind (get o (key "maxByteLength")) (maximum r) := rfl

theorem primitive_option (r : Realm) (v : Value) (no : ∀ o, v ≠ .object o) :
    getArrayBufferMaxByteLengthOption r v = .done none := by
  cases v <;> first | rfl | exact False.elim (no _ rfl)

theorem limit_bound {v : Value} (run : Runs δ h (getArrayBufferMaxByteLengthOption r v)
    final (.ok (some cap))) : cap < 2^53 := by
  by_cases obj : ∃ o, v = .object o
  · obtain ⟨o,rfl⟩ := obj
    rw [object_option] at run
    obtain ⟨_,x,_,tail⟩ := Allocation.split run
    unfold maximum at tail
    split at tail
    · cases tail
    obtain ⟨_,_,coerce,done⟩ := Allocation.split tail
    cases done
    exact Grow.bounded coerce
  · rw [primitive_option _ _ (fun o eq => obj ⟨o,eq⟩)] at run
    cases run

theorem steps :
    Runs δ h (arrayBufferConstructor r shared (some nt) args) final (.ok o) ↔
      ∃ mid after n limit, Runs δ h (interpret (toIndex r.options (argument args 0))) mid (.ok n) ∧
        Runs δ mid (getArrayBufferMaxByteLengthOption r (argument args 1)) after (.ok limit) ∧
        Runs δ after (allocate r shared nt n limit) final (.ok o) := by
  constructor
  · intro run
    change Runs δ h (Program.bind (interpret (toIndex r.options (argument args 0))) _) _ _ at run
    obtain ⟨_,_,first,tail⟩ := Allocation.split run
    obtain ⟨_,_,second,last⟩ := Allocation.split tail
    exact ⟨_,_,_,_,first,second,last⟩
  · rintro ⟨_,_,_,_,first,second,last⟩
    unfold arrayBufferConstructor
    apply Runs.bind_normal first
    exact Runs.bind_normal second last

def State (shared : Bool) (n : Nat) (limit : Option Nat) (b : BufferSlots) : Prop :=
  match shared, limit with
  | false, max => b = localSlots n max
  | true, none => ∃ d, b = {data := some (.shared d n),byteLength := n}
  | true, some k => ∃ d i, i ≠ d ∧ b = {data := some (.shared d k),byteLengthBlock := some (.shared i 8),maxByteLength := some k}

theorem State.flags (valid : State shared n limit b) :
    b.isShared = shared ∧ b.fixed = limit.isNone ∧ b.detached = false ∧
    b.maxByteLength = limit ∧ b.detachKey = none ∧ b.byteLengthBlock.isSome = (shared && limit.isSome) := by
  cases shared with
  | false => change b = _ at valid; subst b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    cases limit with
    | none => obtain ⟨_,rfl⟩ := valid; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    | some k => obtain ⟨_,_,_,rfl⟩ := valid; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem allocated (run : Runs δ h (allocate r shared nt n limit) final (.ok o)) :
    (∀ k, limit = some k → n ≤ k) ∧
    ∃ base p b, Runs δ h (getPrototypeFromConstructor r nt (proto shared)) base (.ok p) ∧
      base.objects o = none ∧ final.objects o = some (filled p b) ∧ State shared n limit b := by
  cases shared with
  | false =>
    obtain ⟨base,p,lookup,fresh,room,rfl⟩ := local_iff.mp run
    exact ⟨fun k eq => (room.2.2 k eq).1,_,_,_,lookup,fresh,ready_at ..,rfl⟩
  | true =>
    cases limit with
    | none =>
      obtain ⟨base,p,d,lookup,fresh,_,_,rfl⟩ := fixed_iff.mp run
      exact ⟨by intros; contradiction,_,_,_,lookup,fresh,fixed_at ..,d,rfl⟩
    | some k =>
      obtain ⟨fits,base,p,d,i,lookup,fresh,_,_,_,_,ne,rfl⟩ := growable_iff.mp run
      exact ⟨fun _ e => by cases e; exact fits,_,_,_,lookup,fresh,growable_at ..,d,i,ne,rfl⟩

theorem exposed_ok {body : Program α} {v : α} :
    Runs δ h (exposeThrow r body) final (.ok v) ↔ Runs δ h body final (.ok v) := by
  refine ⟨fun run => ?_,fun run => run.expose_normal r⟩
  unfold exposeThrow at run
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Conventions.steps_iff] at run
  obtain ⟨_,_,first,last⟩ := run
  obtain ⟨answer,rfl,ran⟩ := ArgumentAudit.captured first
  cases answer with
  | ok result => cases last; exact ran
  | error e =>
    change Runs δ _ (Program.bind (thrownValue r e) fun x => .fail (.thrown x)) _ _ at last
    rcases Conventions.question_iff.mp last with ⟨_,_,_,bad⟩|⟨_,_,bad⟩
    · cases bad
    · contradiction

theorem Record.created_iff (installed : Record r h shared access) {target : Option ObjectId} :
    let d := ecmaDispatch initial opts host policy
    Runs d h (construct (ctor shared r) args target) final (.ok o) ↔
    ∃ last, Runs d (enter h r (ctor shared r))
      (arrayBufferConstructor r shared (some (target.getD (ctor shared r))) args)
      last (.ok o) ∧ final = {last with contexts := h.contexts} := by
  intro d
  rw [installed.construct_iff,wrap,GlobalAudit.restored]
  simp only [exposed_ok,enter,d]

/-- Every normally completed public construction, including a subclass
NewTarget. The allocation point follows all three effectful lookups and
coercions. Freshness is measured at that point. -/
theorem Record.instance_shape (installed : Record r h shared access) {target : Option ObjectId}
    (run : Runs (ecmaDispatch initial opts host policy) h
      (construct (ctor shared r) args target) final (.ok o)) :
    let d := ecmaDispatch initial opts host policy
    ∃ mid after base n limit p b,
      Runs d (enter h r (ctor shared r)) (interpret (toIndex r.options (argument args 0))) mid (.ok n) ∧
      Runs d mid (getArrayBufferMaxByteLengthOption r (argument args 1)) after (.ok limit) ∧
      Runs d after (getPrototypeFromConstructor r (target.getD (ctor shared r)) (proto shared))
        base (.ok p) ∧ base.objects o = none ∧ final.objects o = some (filled p b) ∧
      n < 2^53 ∧ (∀ k, limit = some k → n ≤ k ∧ k < 2^53) ∧ State shared n limit b ∧
      Instances.FreshOrdinary (filled p b) p ∧ final.contexts = h.contexts := by
  obtain ⟨last,raw,rfl⟩ := installed.created_iff.mp run
  obtain ⟨mid,after,len,bound,first,second,made⟩ := steps.mp raw
  obtain ⟨fits,base,p,b,lookup,fresh,result,state⟩ := allocated made
  exact ⟨_,_,_,_,_,_,_,first,second,lookup,fresh,result,Grow.bounded first,
    fun k eq => ⟨fits k eq,limit_bound (eq ▸ second)⟩,state,(fields p b).1,rfl⟩

end Ecma262.Runtime.BufferConstructors
