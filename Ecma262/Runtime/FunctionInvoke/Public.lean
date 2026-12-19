module

public import Ecma262.Runtime.FunctionInvoke.Tail

@[expose] public section

namespace Ecma262.Runtime.FunctionInvoke
open ReferenceRecords
open RegExpReplaceAudit (decimalKey run_decimal readKey readLength run_length length_bound)
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {fn o obj proto target : ObjectId} {args xs : List Value}
  {v x y recv value array ctor : Value} {n i : Nat}
  {c : Cell} {e reason : Abrupt}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

open FunctionPrototype (Link Installed Op publicCall observed installed)
open WeakConstructors (enter)
open CollectionAbrupt (Published)

/-- Publication of the target's normal result or abrupt completion in
the built-in's realm. Only the caller's stack is restored. -/
def publish (r : Realm) (stack : ContextStack) (sem : Effect Value) : Effect Value :=
  fun h final out => match out with
  | .ok v => ∃ m, sem h m (.ok v) ∧ final = {m with contexts := stack}
  | .error e => ∃ m t reason, sem h m (.error reason) ∧
      Published r m reason t e ∧ final = {t with contexts := stack}

theorem observed_as {sem next : Effect Value}
    (same : ∀ m ans, sem (enter h r fn) m ans ↔ next base m ans) :
    ArrayPublic.observe r fn sem h final out ↔
      publish r h.contexts next base final out := by
  cases out <;> simp only [ArrayPublic.observe,same,publish]

/-- Call passes the original thisArg (or undefined) and the remaining
arguments. The logical built-in identity survives the resource release.
The caller's own stack is restored at the return boundary. -/
theorem call_live (ins : Installed r h) (link : Link r h .call fn)
    (found : h.objects target = some c) (ok : c.callable = true) :
    Runs dispatch h (publicCall r .call (.object target) args) final out ↔
      publish r h.contexts (method dispatch target (.call (argument args 0) args.tail))
        (enter h r fn) final out := by
  rw [observed ins link (builtin_call fn)]
  exact observed_as (fun _ _ => call_method found ok)

theorem apply_short (ins : Installed r h) (link : Link r h .apply fn)
    (found : h.objects target = some c) (ok : c.callable = true)
    (short : argument args 1 = .undefined ∨ argument args 1 = .null) :
    Runs dispatch h (publicCall r .apply (.object target) args) final out ↔
      publish r h.contexts (method dispatch target (.call (argument args 0) []))
        (enter h r fn) final out := by
  rw [observed ins link (builtin_apply fn)]
  exact observed_as (fun _ _ => apply_method found ok short)

theorem apply_live (ins : Installed r h) (link : Link r h .apply fn)
    (found : h.objects target = some c) (ok : c.callable = true) :
    Runs dispatch h (publicCall r .apply (.object target) args) final out ↔
      publish r h.contexts
        (followed (supplied dispatch r (argument args 1))
          (tailCall dispatch (.object target) (argument args 0))) (enter h r fn) final out := by
  rw [observed ins link (builtin_apply fn)]
  exact observed_as fun _ _ =>
    forward_live (h := enter h r fn) (target := target) (c := c) found ok

theorem apply_array (ins : Installed r h) (link : Link r h .apply fn)
    (found : h.objects target = some c) (ok : c.callable = true)
    (supplies : argument args 1 = .object obj) :
    Runs dispatch h (publicCall r .apply (.object target) args) final (.ok v) ↔
    ∃ m xs t last cell,
      readLength dispatch r obj lengthKey (enter h r fn) m (.ok xs.length) ∧
      xs.length < 2^53 ∧ gather dispatch obj (List.range xs.length) m t (.ok xs) ∧
      t.objects target = some cell ∧ cell.callable = true ∧
      method dispatch target (.call (argument args 0) xs) {t with contexts := releaseTop t.contexts}
        last (.ok v) ∧ final = {last with contexts := h.contexts} := by
  rw [apply_live ins link found ok,supplies]
  simp only [publish,supplied,reduceCtorEq,or_self,ite_false,followed_ok,arguments_ok,tail_iff]
  constructor
  · rintro ⟨last,⟨t,xs,⟨m,len,safe,read⟩,cell,current,step⟩,back⟩
    split at step
    · exact ⟨m,xs,t,last,cell,len,safe,read,current,by assumption,step,back⟩
    · cases step.2
  · rintro ⟨m,xs,t,last,c,len,safe,read,current,live,step,back⟩
    exact ⟨last,⟨t,xs,⟨m,len,safe,read⟩,c,current,by rw [ite_eq_left live]; exact step⟩,back⟩

/-- The prefix of the failed list creation is described by
arguments_error. A failure here bypasses both the release of resources and the target.
Only the other branch can throw from inside the target. -/
theorem apply_error (ins : Installed r h) (link : Link r h .apply fn)
    (found : h.objects target = some c) (ok : c.callable = true) :
    Runs dispatch h (publicCall r .apply (.object target) args) final (.error e) ↔
    ∃ m t reason,
      (supplied dispatch r (argument args 1) (enter h r fn) m (.error reason) ∨
        ∃ b xs, supplied dispatch r (argument args 1) (enter h r fn) b (.ok xs) ∧
          dispatchCall dispatch (.object target) (argument args 0) xs
            {b with contexts := releaseTop b.contexts} m (.error reason)) ∧
      Published r m reason t e ∧ final = {t with contexts := h.contexts} := by
  rw [apply_live ins link found ok]
  simp only [publish,followed_error,tailCall]

def rejected (r : Realm) (h final : Heap) (out : Outcome Value) :=
  ∃ err, h.objects err = none ∧
    final = h.set err (errorCell (r.errorProto (.native .typeError))) ∧
    out = .error (.thrown (.object err))

theorem rejected_iff {sem : Effect Value}
    (bad : ∀ m ans, sem (enter h r fn) m ans ↔
      m = enter h r fn ∧ ans = .error (.fault .typeError)) :
    ArrayPublic.observe r fn sem h final out ↔ rejected r h final out := by
  cases out with
  | ok => simp [ArrayPublic.observe,bad,rejected]
  | error err =>
    simp only [ArrayPublic.observe,bad,Except.error.injEq,rejected]
    constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,⟨id,fresh,rfl,rfl⟩,rfl⟩
      exact ⟨id,fresh,rfl,rfl⟩
    · rintro ⟨id,fresh,rfl,rfl⟩
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨id,fresh,rfl,rfl⟩,rfl⟩

theorem reject_both (ins : Installed r h)
    (no : (∀ id, ctor ≠ .object id) ∨
      ∃ o c, ctor = .object o ∧ h.objects o = some c ∧ c.callable = false) :
    (Runs dispatch h (publicCall r .call ctor args) final out ↔ rejected r h final out) ∧
    (Runs dispatch h (publicCall r .apply ctor args) final out ↔ rejected r h final out) := by
  have bad (fn : ObjectId) (items : Effect (List Value)) (m : Heap) (ans : Outcome Value) :
      forward dispatch ctor (argument args 0) items (enter h r fn) m ans ↔
        m = enter h r fn ∧ ans = .error (.fault .typeError) := by
    rcases no with primitive|⟨o,c,rfl,found,no⟩
    · rw [forward_primitive primitive]; rfl
    · exact forward_failed (h := enter h r fn) (target := o) (c := c) found no
  obtain ⟨f,left⟩ := ins.methods .call
  obtain ⟨g,right⟩ := ins.methods .apply
  rw [observed ins left (builtin_call f),observed ins right (builtin_apply g)]
  exact ⟨rejected_iff (bad f _),rejected_iff (bad g _)⟩

end Ecma262.Runtime.FunctionInvoke
