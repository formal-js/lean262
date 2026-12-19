module

public import Ecma262.Runtime.HostLayer.Permission
public import Ecma262.Runtime.JobCallback.Laws

@[expose] public section

namespace Ecma262.Runtime.HostLayer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {fn : ObjectId} {cb : JobCallback}
  {recv : Value} {args : List Value} {out : Outcome Value} {browser : Bool}

def Called (δ : Dispatch) (h : Heap) (fn : ObjectId) (recv : Value) (args : List Value)
    (f : Heap) (out : Outcome Value) : Prop :=
  ∃ c, h.objects fn = some c ∧
    if c.callable then ∃ p, δ.body h.contexts fn c (.call recv args) = some p ∧ Runs δ h p f out
    else f = h ∧ out = .error (.fault .typeError)

theorem call_iff :
    Runs δ h (call (.object fn) recv args) f out ↔ Called δ h fn recv args f out := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨c,live,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      refine ⟨c,live,?_⟩
      cases e : c.callable
      · simp [Program.bind,e] at *
        cases tail
        exact ⟨rfl,rfl⟩
      · simp [Program.bind,e] at *
        obtain ⟨c',p,seen,g,exec⟩ := Conventions.method_iff.mp tail
        cases Option.some.inj (seen.symm.trans live)
        exact ⟨p,g,exec⟩
  · rintro ⟨c,live,proof⟩
    refine .step (.read live) ?_
    cases e : c.callable <;> simp [Program.bind,e] at *
    · obtain ⟨rfl,rfl⟩ := proof
      exact .done
    · obtain ⟨_,g,exec⟩ := proof
      exact .step (.invoke live g exec) .done


/-- The internal [[Call]] signature is required only for the receiver,
arguments and live method in the heap where the call actually occurs. -/
def CallSignature (δ : Dispatch) (h : Heap) (fn : ObjectId) (recv : Value)
    (args : List Value) : Prop :=
  ∀ c p, h.objects fn = some c → c.callable = true →
    δ.body h.contexts fn c (.call recv args) = some p →
    ∀ f result, Runs δ h p f result → Host.normalOrThrow result = true

theorem signature_iff : CallSignature δ h fn recv args ↔
    ∀ f result, Runs δ h (call (.object fn) recv args) f result →
      Host.normalOrThrow result = true := by
  constructor
  · intro valid _ _ run
    obtain ⟨c,live,effect⟩ := call_iff.mp run
    split at effect
    next ok =>
      obtain ⟨_,body,exec⟩ := effect
      exact valid _ _ live ok body _ _ exec
    next => rw [effect.2]; rfl
  · intro valid c p live ok body _ _ exec
    apply valid _ _
    apply call_iff.mpr
    exact ⟨c,live,by rw [ite_eq_left ok]; exact ⟨p,body,exec⟩⟩

/-- Which heap and host metadata reach the user's function. -/
def Prepared (δ : Dispatch) (browser : Bool) (h : Heap) (cb : JobCallback)
    (recv : Value) (args : List Value) (start : Heap) (token : Option Nat) : Prop :=
  if browser then Runs δ h (δ.host.enterJobCallback cb recv args) start (.ok token)
  else start = h ∧ token = none

def Restored (δ : Dispatch) (browser : Bool) (cb : JobCallback) (recv : Value)
    (args : List Value) (token : Option Nat) (finish : Heap) (out : Outcome Value)
    (f : Heap) : Prop :=
  if browser then Runs δ finish (δ.host.leaveJobCallback cb recv args token out) f (.ok ())
  else f = finish

theorem callback_iff :
    Runs δ h (hostCallJobCallback browser cb recv args) f out ↔
    ∃ start token finish, Prepared δ browser h cb recv args start token ∧
      Called δ start cb.callback recv args finish out ∧
      Restored δ browser cb recv args token finish out f := by
  cases browser
  · rw [JobCallback.default_call,call_iff]
    constructor
    · exact fun actual => ⟨h,none,f,⟨rfl,rfl⟩,actual,rfl⟩
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,actual,rfl⟩
      exact actual
  · rw [JobCallback.browser_call]
    simp only [Prepared,Restored,ite_true,call_iff]

theorem callback (valid : ∀ start token, Prepared δ browser h cb recv args start token →
    CallSignature δ start cb.callback recv args)
    (run : Runs δ h (hostCallJobCallback browser cb recv args) f out) :
    Host.normalOrThrow out = true := by
  obtain ⟨start,token,_,prepare,actual,_⟩ := callback_iff.mp run
  exact signature_iff.mp (valid start token prepare) _ _ (call_iff.mpr actual)

/-- For the mandatory non-browser hook the condition is also necessary. -/
theorem default_iff : CallSignature δ h cb.callback recv args ↔
    ∀ f out, Runs δ h (hostCallJobCallback false cb recv args) f out →
      Host.normalOrThrow out = true := signature_iff

end Ecma262.Runtime.HostLayer
