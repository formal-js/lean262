module

public import Ecma262.Runtime.RegExpExecAudit.Pair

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

open RegExpPublic (Installed Link)
open RegExpInstances (afterInit afterAlloc)
open StringInstances (Query invoke_iff)
open WeakConstructors (enter)
open PromiseAudit (Code)

namespace Interior
variable {exe : ObjectId}

theorem inherits (ok : Installed r h) (link : Link r h .exec exe) (fresh : h.objects obj = none)
    (fn : ObjectId) : Query dispatch (enter (positioned r h obj) r fn)
      (get obj (key "exec")) (.object exe) := by
  let start := enter (positioned r h obj) r fn
  let c := update (ready r) (.ofInt 1)
  have live : start.objects obj = some c := Heap.get_set ..
  have methods : RegExpInstances.OrdinaryMethods dispatch := RegExpInstances.ecma initial opts host policy
  have absent : c.base.own (key "exec") = none := rfl
  have parent : c.base.prototype = some r.regExpProto := rfl
  have desc : Query dispatch start (invoke obj (.own (key "exec"))) none := by
    have d := methods start.contexts obj c (.own (key "exec")) rfl rfl
    rw [ordinaryBody,absent] at d
    exact fun _ _ => (invoke_iff live d).trans (Query.done _ _ _ _ _)
  have proto : Query dispatch start (invoke obj .getProto) (some r.regExpProto) := by
    have d := methods start.contexts obj c .getProto rfl rfl
    rw [ordinaryBody,parent] at d
    exact fun _ _ => (invoke_iff live d).trans (Query.done _ _ _ _ _)
  obtain ⟨p,found,kind,normal,_⟩ := ok.prototype
  have diff : r.regExpProto ≠ obj := by
    intro eq
    rw [eq,fresh] at found
    contradiction
  have now : start.objects r.regExpProto = some p := by
    change (positioned r h obj).objects r.regExpProto = _
    simp only [positioned,built,afterInit,ite_true,afterAlloc,Heap.get_other _ _ _ _ diff,found]
  have prop : StandardObjects.own h r.regExpProto (key "exec") =
      some (StandardObjects.Attributes.data {} (.object exe)) := link.1
  simp only [StandardObjects.own,found,Option.bind_some,StandardObjects.Attributes.data] at prop
  have read : Query dispatch start (invoke r.regExpProto (.get (key "exec") (.object obj))) (.object exe) :=
    ProxyAudit.exact_data now ⟨methods _ _ _ _ kind normal,fun _ => methods _ _ _ _ kind normal⟩ prop _
  intro final out
  rw [get,invoke_iff (p := ordinaryGet obj (key "exec") (.object obj)) live (methods _ _ _ _ rfl rfl)]
  exact desc.bind_iff.trans (proto.bind_iff.trans (read final out))

/-- With an inherited callable exec method, RegExpExec returns the
object produced by calling it. -/
theorem execute_object (lookup : Query δ h (get obj (key "exec")) (.object exe))
    (code : Code r h exe (.regExpMethod .exec)) {z : Heap} {a : ObjectId}
    (ran : Runs δ h (call (.object exe) (.object obj) [.string s]) z (.ok (.object a))) :
    execute δ r obj s h z (.ok (some a)) := by
  have read : readKey δ obj (key "exec") h = success (.object exe) h := by
    funext z answer
    apply propext
    rw [readKey,←run_invoke]
    exact lookup z answer
  obtain ⟨_,live,_,_,callable⟩ := code.live
  have atKey {k : Value → Effect (Option ObjectId)} :
      followed (readKey δ obj (key "exec")) k h z (.ok (some a)) ↔ k (.object exe) h z (.ok (some a)) := by
    simp only [followed,read,success]
    grind
  rw [execute,atKey,callable_at live,ite_eq_left callable,←run_call]
  exact .inl ⟨_,_,ran,⟨rfl,rfl⟩⟩

/-- The ordinary inherited exec method succeeds on the same receiver, so
test returns true. No shadow property, getter, or host behavior is
assumed. The only premise is an unused identity for the result array. -/
theorem test_inside (ok : Installed r h) (fresh : h.objects obj = none)
    (arr : ObjectId) (free : (rewound r h obj).objects arr = none) :
    ∃ fn, Link r h .test fn ∧ ∃ final, Runs dispatch (positioned r h obj)
      (call (.object fn) (.object obj) [.string input]) final (.ok (.boolean true)) := by
  obtain ⟨fn,test⟩ := ok.members .test rfl
  obtain ⟨exe,exec⟩ := ok.members .exec rfl
  refine ⟨fn,test,?_⟩
  let start := enter (positioned r h obj) r fn
  have code : Code r start exe (.regExpMethod .exec) := ⟨(retains fresh exec.code).live⟩
  have read : Data start obj (update (ready r) (.ofInt 1)) (.number (.ofInt 1)) true :=
    ⟨Heap.get_set ..,rfl,rfl,rfl⟩
  have bare : Bare.NoCaptures (data r.browser).pattern := by
    cases r.browser <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,hit,first0⟩ := inside r.browser
  let after := Bare.recorded start obj (update (ready r) (.ofInt 1)) (data r.browser) 0
  have avail : after.objects arr = none := by
    have same : after.objects = (rewound r h obj).objects := by
      unfold after rewound Bare.recorded; split <;> rfl
    rw [same]; exact free
  have called := (Bare.public_hit (initial := initial) (opts := opts) (host := host)
    (policy := policy) (i := 1) code read (by decide) (slots := data r.browser) rfl bare
    rfl (by rw [first0]; decide) hit (f := Bare.filled r input ((data r.browser).start input 1) 0 after arr)
    (out := .ok (.object arr))).mpr ⟨arr,avail,rfl,rfl⟩
  have effective : effect dispatch r .test (.object obj) (.string input) start
      (Bare.filled r input ((data r.browser).start input 1) 0 after arr) (.ok (.boolean true)) := by
    rw [test_string]
    exact followed_ok.mpr ⟨_,some arr,execute_object (inherits ok exec fresh fn) code called,rfl,rfl⟩
  exact ⟨_,(public_iff (op := .test) (retains fresh test.code)).mpr ⟨_,effective,rfl⟩⟩

end Interior
end Ecma262.Runtime.RegExpExecAudit
