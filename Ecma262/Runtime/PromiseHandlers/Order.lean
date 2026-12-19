module

public import Ecma262.Runtime.PromiseHandlers.Methods
public import Ecma262.Runtime.PromiseAudit.States.Then

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open ReferenceRecords PromiseAudit ArgumentAudit
open ArrayJoin (invoked run_invoked)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r caller : Realm} {h f m : Heap} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
    {fn o ctor a b : ObjectId} {recv callback v : Value} {args : List Value}
    {out : Outcome Value} {side : Bool} {err : Abrupt}
local notation "dispatch" => ecmaDispatch caller opts host policy

/-- Invoke dynamically looks up then even for a non-promise. The
receiver passed to both Get and Call is the original value. -/
theorem catching_iff :
    Runs δ h (PromiseFn.catchError r recv callback) f out ↔
      (∃ boxed obj, objectFor r recv h boxed (.ok obj) ∧
        ((∃ mid g, method δ obj (.get (key "then") recv) boxed mid (.ok g) ∧
          dispatchCall δ g recv [.undefined,callback] mid f out) ∨
          ∃ e, method δ obj (.get (key "then") recv) boxed f (.error e) ∧ out = .error e)) ∨
      ∃ e, objectFor r recv h f (.error e) ∧ out = .error e := by
  change run _ _ _ _ _ ↔ _
  rw [catch_body]; rfl

theorem non_object (bad : recv.kind ≠ .object) :
    Runs dispatch h (PromiseFn.finallyDo r recv callback) f out ↔
      f = h ∧ out = .error (.fault .typeError) := by
  change run _ _ _ _ _ ↔ _
  rw [finally_body,finishing]
  cases recv <;> first | exact False.elim (bad rfl) | rw [expectObject,followed_failure]; rfl
  all_goals simp

def both (h : Heap) (r : Realm) (ctor fn a b : ObjectId) :=
  close (close h r a (.finallyDo ctor fn false) 1) r b (.finallyDo ctor fn true) 1

structure Handlers (r : Realm) (h : Heap) (ctor fn a b : ObjectId) : Prop where
  distinct : a ≠ b
  yes : Entry r h a (.promiseClosure (.finallyDo ctor fn false)) JSString.empty 1 false
  no : Entry r h b (.promiseClosure (.finallyDo ctor fn true)) JSString.empty 1 false

theorem handlers (fresh : h.objects a = none) (free : h.objects b = none) (ne : a ≠ b) :
    Handlers r (both h r ctor fn a b) ctor fn a b ∧ States.Extends h (both h r ctor fn a b) := by
  have free' : (close h r a (.finallyDo ctor fn false) 1).objects b = none :=
    (unchanged _ _ _ _ _ ne.symm).trans free
  exact ⟨⟨ne,closure_entry ((unchanged _ _ _ _ _ ne).trans (closed ..)),
    closure_entry (closed ..)⟩,(States.Extends.closure fresh _ _ _).trans
      (States.Extends.closure free' _ _ _)⟩

theorem make_then {result : Outcome α} {op : PromiseClosure} {n : Nat} {k : ObjectId → Effect α} :
    followed (make r op n) k h f result ↔
      ∃ a, h.objects a = none ∧ k a (close h r a op n) f result := by
  simp only [followed,make]
  grind

theorem before_pair {result : Outcome α} {k : ObjectId → ObjectId → Effect α} :
    (followed (make r (.finallyDo ctor fn false) 1) fun a =>
      followed (make r (.finallyDo ctor fn true) 1) (k a)) h f result ↔
      ∃ a b, h.objects a = none ∧ h.objects b = none ∧ a ≠ b ∧
        k a b (both h r ctor fn a b) f result := by
  simp only [make_then]
  constructor
  · rintro ⟨a,fresh,b,free,go⟩
    have ne : a ≠ b := by rintro rfl; rw [closed] at free; contradiction
    rw [unchanged _ _ _ _ _ ne.symm] at free
    exact ⟨_,_,fresh,free,ne,go⟩
  · rintro ⟨a,b,fresh,free,ne,go⟩
    exact ⟨a,fresh,b,(unchanged _ _ _ _ _ ne.symm).trans free,go⟩

def forward (δ : Dispatch) (r : Realm) (o ctor : ObjectId) (callback : Value) :=
  followed (slot Cell.callable callback) fun ok =>
    if ok then
      followed (expectObject callback) fun fn =>
      followed (make r (.finallyDo ctor fn false) 1) fun a =>
      followed (make r (.finallyDo ctor fn true) 1) fun b =>
        invoked δ r (.object o) (key "then") [.object a,.object b]
    else invoked δ r (.object o) (key "then") [callback,callback]

theorem order :
    Runs dispatch h (PromiseFn.finallyDo r (.object o) callback) f out ↔
      (∃ mid ctor, Runs dispatch h (speciesConstructor r o r.promiseConstructor) mid (.ok ctor) ∧
        forward dispatch r o ctor callback mid f out) ∨
      ∃ e, Runs dispatch h (speciesConstructor r o r.promiseConstructor) f (.error e) ∧
        out = .error e := by
  change run _ _ _ _ _ ↔ _
  simp only [finally_body,finishing,expectObject,followed_success,
    ← run_species,forward]
  rfl

private theorem fix_step {a : α} {rel : Effect α} {k : α → Effect β} {endState : Outcome β}
    (fixed : ∀ mid ans, rel h mid ans ↔ mid = h ∧ ans = .ok a) :
    followed rel k h f endState ↔ k a h f endState := by
  simp only [followed,fixed]
  grind

theorem skipped (no : slot Cell.callable callback h h (.ok false)) :
    forward δ r o ctor callback h f out ↔
      Runs δ h (invokeValue r (.object o) (key "then") [callback,callback]) f out := by
  have fixed : ∀ mid result, slot Cell.callable callback h mid result ↔
      mid = h ∧ result = .ok false := by
    intro mid result
    cases callback <;> try rfl
    simp only [slot,followed,objectSlot,success] at no ⊢
    grind
  rw [← show run δ (invokeValue r (.object o) (key "then") [callback,callback]) h f out ↔
    Runs δ h _ f out from Iff.rfl,run_invoked]
  simp only [forward,followed,fixed]
  grind

theorem paired (yes : Has h Cell.callable fn) :
    forward δ r o ctor (.object fn) h f out ↔
      ∃ a b, h.objects a = none ∧ h.objects b = none ∧ a ≠ b ∧
        Runs δ (both h r ctor fn a b)
          (invokeValue r (.object o) (key "then") [.object a,.object b]) f out := by
  obtain ⟨c,found,ok⟩ := yes
  have fixed : ∀ mid result, slot Cell.callable (.object fn) h mid result ↔
      mid = h ∧ result = .ok true := by
    intro mid result
    simp only [slot,followed,objectSlot,success]
    grind
  rw [forward,fix_step fixed,ite_eq_left rfl,expectObject,followed_success,before_pair]
  simp only [←run_invoked]
  rfl

theorem cleanup_iff :
    Runs dispatch h (promiseFinally r ctor fn side v) f out ↔
      (∃ e, Runs dispatch h (call (.object fn) .undefined []) f (.error e) ∧ out = .error e) ∨
      ∃ mid result, Runs dispatch h (call (.object fn) .undefined []) mid (.ok result) ∧
        ((∃ e, Runs dispatch mid (promiseResolve r ctor result) f (.error e) ∧ out = .error e) ∨
        ∃ ready p thunk, Runs dispatch mid (promiseResolve r ctor result) ready (.ok p) ∧
          ready.objects thunk = none ∧
          Runs dispatch (close ready r thunk (.thunk v side) 0)
            (invokeValue r (.object p) (key "then") [.object thunk]) f out) := by
  change run _ _ _ _ _ ↔ _
  rw [cleanup_body,cleanup,←run_call]
  simp only [←run_promise,←run_invoked]
  constructor
  · rintro (⟨mid,x,call,(⟨ready,p,step,k⟩|err)⟩|err)
    · obtain ⟨a,free,last⟩ := make_then.mp k
      exact .inr ⟨_,_,call,.inr ⟨_,_,_,step,free,last⟩⟩
    · exact .inr ⟨_,_,call,.inl err⟩
    · exact .inl err
  · rintro (err|⟨mid,x,call,(err|⟨ready,p,a,step,free,last⟩)⟩)
    · exact .inr err
    · exact .inl ⟨_,_,call,.inr err⟩
    · exact .inl ⟨_,_,call,.inl ⟨_,_,step,make_then.mpr ⟨a,free,last⟩⟩⟩

end Ecma262.Runtime.PromiseHandlers
