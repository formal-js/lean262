module

public import Ecma262.Runtime.RegExpExecAudit.Bare
public import Ecma262.Runtime.RegExpExecAudit.Through
public import Ecma262.Runtime.RegExpExecAudit.Override
public import Ecma262.Runtime.RegExpExecAudit.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open PromiseAudit (Code)
open WeakConstructors (enter)
open ArrayPublic (observe)
variable {op : Op}

def Reject (h : Heap) (op : Op) (recv : Value) : Prop :=
  match recv with
  | .object obj => op = .exec ∧ ∃ c, h.objects obj = some c ∧ c.regExpMatcher = false
  | _ => True

theorem rejected (bad : Reject h op recv) :
    effect δ r op recv arg h f out ↔ f = h ∧ out = .error (.fault .typeError) := by
  cases recv <;> try rfl
  obtain ⟨rfl,c,live,unbranded⟩ := bad
  rw [effect,object_at live,unbranded]
  rfl

def TypeError (r : Realm) (h f : Heap) (out : Outcome Value) :=
  ∃ id, h.objects id = none ∧ f = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
    out = .error (.thrown (.object id))

private theorem materialize {sem : Effect Value}
    (fault : ∀ mid o, sem (enter h r fn) mid o ↔ mid = enter h r fn ∧ o = .error (.fault .typeError)) :
    observe r fn sem h f out ↔ TypeError r h f out := by
  cases out with
  | ok v => simp [ArrayPublic.observe,fault,TypeError]
  | error e =>
    simp only [ArrayPublic.observe,fault,Except.error.injEq,TypeError]
    constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,pub,rfl⟩
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨id,free,rfl,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩
      cases eq
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

/-- The rejection precedes every observable access to the input, even
when receiver and argument alias. The error is allocated in the realm
of the borrowed method. -/
theorem reject_iff (entry : Code r h fn (.regExpMethod op.code)) (bad : Reject h op recv) :
    Runs dispatch h (call (.object fn) recv args) f out ↔ TypeError r h f out := by
  rw [public_iff (op := op) entry]
  apply materialize
  exact fun _ _ => rejected (by cases recv <;> exact bad)

theorem Data.frozen_public (entry : Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) false) (small : i < 2^53)
    (found : c.regExp = some slots) (change : needsIndex slots = true)
    (available : first s slots i ≠ .blocked) :
    Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out ↔ TypeError r h f out := by
  rw [public_iff (op := .exec) entry]
  apply materialize
  intro mid o
  have live : Data (enter h r fn) obj c (.number (.ofInt i)) false :=
    ⟨read.found,read.ordinary,read.plain,read.desc⟩
  change effect dispatch r .exec (.object obj) (.string s) _ _ _ ↔ _
  rw [exec_string live.found found]
  simp [followed,live.frozen (RegExpInstances.ecma initial opts host policy) small found change available,and_assoc]

theorem Data.missed_public (entry : Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (change : needsIndex slots = true)
    (miss : first s slots i = .miss) :
    Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out ↔
      f = h.set obj (update c .zero) ∧ out = .ok .null := by
  have live : Data (enter h r fn) obj c (.number (.ofInt i)) true :=
    ⟨read.found,read.ordinary,read.plain,read.desc⟩
  have ordinary : RegExpInstances.OrdinaryMethods dispatch := RegExpInstances.ecma initial opts host policy
  have raw : ∀ mid o, effect dispatch r .exec (.object obj) (.string s) (enter h r fn) mid o ↔
      mid = (enter h r fn).set obj (update c .zero) ∧ o = .ok .null := by
    intro mid o
    rw [exec_string live.found found]
    simp only [followed,live.numeric_exec ordinary small found,change,ite_true,miss,settle,save,
      live.store ordinary,success]
    simp [and_assoc]
    rfl
  rw [public_iff (op := .exec) entry]
  change observe r fn (effect dispatch r .exec (.object obj) (.string s)) h f out ↔ _
  cases out <;> simp [ArrayPublic.observe,raw,And.comm]
  intro _
  rfl

end Ecma262.Runtime.RegExpExecAudit
