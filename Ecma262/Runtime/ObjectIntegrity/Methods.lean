module

public import Ecma262.Runtime.ObjectIntegrity.Ordinary
public import Ecma262.Runtime.ObjectPublic

@[expose] public section

namespace Ecma262.Runtime.ObjectIntegrity
open ReferenceRecords OperatorsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {r initial : Realm} {δ : Dispatch} {h z : Heap} {o : ObjectId} {c : Cell}
  {v recv : Value} {args : List Value} {e : Abrupt} {level : Level}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The four object-level operations with the two integrity levels. -/
inductive Action where
  | prevent | extensible | restrict (level : Level) | test (level : Level)
  deriving DecidableEq

def Action.op : Action → ObjectPublic.Op
  | .prevent => .ctor .preventExtensions
  | .extensible => .ctor .isExtensible
  | .restrict .sealed => .ctor .seal
  | .restrict .frozen => .ctor .freeze
  | .test .sealed => .ctor .isSealed
  | .test .frozen => .ctor .isFrozen

def Action.program (v : Value) : Action → Program Value
  | .prevent => ObjectFn.preventExtensions v
  | .extensible => ObjectFn.extensible v
  | .restrict l => ObjectFn.restrict l v
  | .test l => ObjectFn.test l v

def Action.primitive (v : Value) : Action → Value
  | .prevent | .restrict _ => v
  | .extensible => .boolean false
  | .test _ => .boolean true

def enforce (o : ObjectId) (task : Effect Bool) : Effect Value :=
  followed task fun ok => if ok then success (.object o) else failure .typeError

def report (task : Effect Bool) : Effect Value :=
  followed task fun ok => success (.boolean ok)

def onObject (δ : Dispatch) (o : ObjectId) : Action → Effect Value
  | .prevent => enforce o (method δ o .prevent)
  | .extensible => report (method δ o .extensible)
  | .restrict l => enforce o (setLevel δ o l)
  | .test l => report (testLevel δ o l)

def perform (δ : Dispatch) (act : Action) : Value → Effect Value
  | .object o => onObject δ o act
  | other => success (act.primitive other)

theorem on_object (act : Action) :
    run δ (act.program (.object o)) = onObject δ o act := by
  cases act <;>
    simp only [Action.program,onObject,ObjectFn.preventExtensions,ObjectFn.extensible,
      ObjectFn.restrict,ObjectFn.test,isExtensible,checkSuccess,report,enforce,
      Bind.bind,pure,run_bind,run_invoke,run_set,run_test,run_done,followed_assoc]
  all_goals
    congr 1
    funext ok
    cases ok <;> simp only [Bool.false_eq_true,ite_false,ite_true,run_done,run_raise,
      followed_failure,followed_success]

theorem run_perform (act : Action) :
    run δ (act.program v) = perform δ act v := by
  cases v
  case object => exact on_object act
  all_goals cases act <;> exact run_done _

theorem algorithm (act : Action) :
    run δ (ObjectPublic.implementation r act.op recv args) = perform δ act (argument args 0) := by
  suffices ObjectPublic.implementation r act.op recv args = act.program (argument args 0) by
    rw [this,run_perform]
  cases act with
  | restrict l | test l => cases l <;> rfl
  | _ => rfl

theorem primitive (act : Action) (non : v.kind ≠ .object) :
    TemplateAudit.Exact δ h (act.program v) h (act.primitive v) := by
  intro last out
  change run δ _ _ _ _ ↔ _
  rw [run_perform]
  cases v <;> first | exact Iff.rfl | exact False.elim (non rfl)

theorem enforce_ok {task : Effect Bool} :
    enforce o task h z (.ok v) ↔ task h z (.ok true) ∧ v = .object o := by
  rw [enforce,followed_ok]
  constructor
  · rintro ⟨_,(_|_),step,rest⟩
    · cases rest.2
    · obtain ⟨rfl,eq⟩ := rest; exact ⟨step,Except.ok.inj eq⟩
  · rintro ⟨yes,rfl⟩; exact ⟨_,true,yes,rfl,rfl⟩

theorem enforce_error {task : Effect Bool} :
    enforce o task h z (.error e) ↔ task h z (.error e) ∨ task h z (.ok false) ∧ e = .fault .typeError := by
  rw [enforce,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨_,(_|_),step,rest⟩
    · obtain ⟨rfl,eq⟩ := rest; exact ⟨step,Except.error.inj eq⟩
    · cases rest.2
  · rintro ⟨no,rfl⟩; exact ⟨_,false,no,rfl,rfl⟩

/-- A refusal or a throw leaves all previously observable effects
intact, including a successful PreventExtensions before a failed key. -/
theorem restrict_error : Runs δ h (ObjectFn.restrict level (.object o)) z (.error e) ↔
    Failure δ o .prevent true (change δ o level) h z e ∨
      method δ o .prevent h z (.ok false) ∧ e = .fault .typeError := by
  change run δ ((Action.restrict level).program (.object o)) _ _ _ ↔ _
  rw [on_object,onObject,enforce_error,set_error,refused]

theorem test_abrupt : Runs δ h (ObjectFn.test level (.object o)) z (.error e) ↔
    Failure δ o .extensible false (inspect δ o level) h z e := by
  change run δ ((Action.test level).program (.object o)) _ _ _ ↔ _
  rw [on_object,onObject,report,followed_error,test_error]
  simp [success]

theorem installed (ins : ObjectPublic.Installed r h) (act : Action) (recv : Value)
    (args : List Value) :
    ∃ fn, ObjectPublic.Link r h act.op fn ∧ ∀ f out,
      Runs dispatch h (ObjectPublic.publicCall r act.op recv args) f out ↔
      ArrayPublic.observe r fn (perform dispatch act (argument args 0)) h f out := by
  exact ObjectPublic.installed ins act.op (by
    cases act with
    | restrict l | test l => cases l <;> rfl
    | _ => rfl) (algorithm act)

def target (act : Action) (h : Heap) (o : ObjectId) (c : Cell) : Heap :=
  match act with
  | .prevent => replace h o {c with base := c.base.preventExtensions}
  | .restrict l => replace h o {c with base := result l c.base}
  | _ => h

def response (act : Action) (o : ObjectId) (c : Cell) : Value :=
  match act with
  | .prevent | .restrict _ => .object o
  | .extensible => .boolean c.base.extensible
  | .test l => .boolean (satisfies l c.base)

theorem ordinary (use : Standard δ o c) (found : h.objects o = some c) (act : Action) :
    Gives (onObject δ o act) h (target act h o c) (response act o c) := by
  cases act with
  | prevent => exact Gives.bind (prevent use found) (.pure _ _)
  | extensible => exact Gives.bind (check use found) (.pure _ _)
  | restrict l => exact Gives.bind (ordinary_set use found l) (.pure _ _)
  | test l => exact Gives.bind (ordinary_test use found l) (.pure _ _)

/-- Both directions through the installed property and actual call,
for every string and symbol key, with the exact final heap. -/
theorem public_ordinary (ins : ObjectPublic.Installed r h)
    (found : h.objects o = some c) (tag : c.flavor = .ordinary) (plain : c.typedArray = none)
    (act : Action) (recv : Value) (tail : List Value) :
    TemplateAudit.Exact dispatch h (ObjectPublic.publicCall r act.op recv (.object o::tail))
      (target act h o c) (response act o c) := by
  obtain ⟨fn,_,pub⟩ := installed (initial := initial) (opts := opts) (host := host) (policy := policy)
    ins act recv (.object o::tail)
  have entered : (WeakConstructors.enter h r fn).objects o = some c := found
  have law := ordinary (δ := dispatch) (standard tag plain o) entered act
  unfold Gives at law
  have back : {(target act (WeakConstructors.enter h r fn) o c) with contexts := h.contexts} =
      target act h o c := by cases act <;> rfl
  intro last out
  rw [pub]
  change ArrayPublic.observe r fn (onObject dispatch o act) h last out ↔ _
  cases out with
  | ok v =>
    simp only [ArrayPublic.observe,law,Except.ok.injEq]
    constructor
    · rintro ⟨_,⟨rfl,eq⟩,rfl⟩; exact ⟨back,eq⟩
    · rintro ⟨rfl,eq⟩; exact ⟨_,⟨rfl,eq⟩,back.symm⟩
  | error e => simp [ArrayPublic.observe,law]

end Ecma262.Runtime.ObjectIntegrity
