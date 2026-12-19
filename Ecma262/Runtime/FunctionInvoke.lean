module

public import Ecma262.Runtime.FunctionInvoke.Chain
public import Ecma262.Runtime.FunctionInvoke.Realm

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

open ComparisonAudit

/-- The receiver itself is subject to OrdinaryHasInstance. Its own
@@hasInstance is not consulted. On encountering a bound target we
use the full operator, including GetMethod with the original instance
as the sole argument to a non-null handler. -/
def test (δ : Dispatch) (r : Realm) (v : Value) : Value → Effect Bool
  | .object fn => withoutHook δ r fn v false
  | _ => success false

theorem run_test : run δ (ordinaryHasInstance r ctor v) = test δ r v ctor := by
  cases ctor <;> first | exact inherited | skip
  all_goals exact (primitive_instance (by intro id eq; contradiction)).2

def hasInstance (δ : Dispatch) (r : Realm) (ctor : Value) (args : List Value) :=
  followed (test δ r (argument args 0) ctor) fun b => success (Value.boolean b)

theorem builtin_test (fn : ObjectId) :
    run δ (builtinCall r fn Op.hasInstance.code ctor args opts) = hasInstance δ r ctor args := by
  rw [Op.code,builtin_instance,hasInstance,←run_test,run_ordinary]

theorem public_test (ins : Installed r h) :
    ∃ fn, Link r h .hasInstance fn ∧ ∀ f out,
      Runs dispatch h (publicCall r .hasInstance ctor args) f out ↔
        ArrayPublic.observe r fn (hasInstance dispatch r ctor args) h f out :=
  installed ins .hasInstance builtin_test

theorem test_ok (ins : Installed r h) (link : Link r h .hasInstance fn) :
    Runs dispatch h (publicCall r .hasInstance ctor args) final (.ok v) ↔
    ∃ m b, test dispatch r (argument args 0) ctor (enter h r fn) m (.ok b) ∧
      v = .boolean b ∧ final = {m with contexts := h.contexts} := by
  rw [observed ins link (builtin_test fn)]
  simp only [ArrayPublic.observe,hasInstance,followed_ok,success,Except.ok.injEq]
  constructor
  · rintro ⟨_,⟨m,b,step,rfl,rfl⟩,rfl⟩
    exact ⟨_,b,step,rfl,rfl⟩
  · rintro ⟨m,b,step,rfl,rfl⟩
    exact ⟨m,⟨_,_,step,rfl,rfl⟩,rfl⟩

theorem test_error (ins : Installed r h) (link : Link r h .hasInstance fn) :
    Runs dispatch h (publicCall r .hasInstance ctor args) final (.error e) ↔
    ∃ m t reason, test dispatch r (argument args 0) ctor (enter h r fn) m (.error reason) ∧
      Published r m reason t e ∧ final = {t with contexts := h.contexts} := by
  rw [observed ins link (builtin_test fn)]
  simp [ArrayPublic.observe,hasInstance,followed_error,success]

theorem test_bound (found : h.objects o = some c) (ok : c.callable = true)
    (flavor : c.flavor = .bound target recv xs) :
    test δ r v (.object o) h final out ↔ custom δ r target v h final out := by
  rw [← run_test]
  exact bound found ok flavor

theorem test_ordinary (found : h.objects o = some c) (ok : c.callable = true)
    (plain : ∀ target recv xs, c.flavor ≠ .bound target recv xs) :
    test δ r v (.object o) h final out ↔ searchPath δ o v h final out := by
  rw [test,withoutHook,object_at found,ok,ite_eq_left rfl]
  unfold byCell
  cases eq : c.flavor <;> first | exact Iff.rfl | exact (plain _ _ _ eq).elim

theorem test_false (no : (∀ id, ctor ≠ .object id) ∨
      ∃ o c, ctor = .object o ∧ h.objects o = some c ∧ c.callable = false) :
    test δ r v ctor h final out ↔ final = h ∧ out = .ok false := by
  rcases no with primitive|⟨o,c,rfl,live,no⟩
  · cases ctor <;> first | rfl | exact False.elim (primitive _ rfl)
  · rw [test,withoutHook,object_at live,no]; rfl

theorem reject_instance (ins : Installed r h)
    (no : (∀ id, ctor ≠ .object id) ∨
      ∃ o c, ctor = .object o ∧ h.objects o = some c ∧ c.callable = false) :
    Runs dispatch h (publicCall r .hasInstance ctor args) final out ↔
      final = h ∧ out = .ok (.boolean false) := by
  obtain ⟨fn,link⟩ := ins.methods .hasInstance
  have same : (∀ id, ctor ≠ .object id) ∨
      ∃ o c, ctor = .object o ∧ (enter h r fn).objects o = some c ∧ c.callable = false := no
  cases out with
  | ok =>
    rw [test_ok ins link]
    simp only [test_false same,Except.ok.injEq]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩
  | error => simp [test_error ins link,test_false same]

end Ecma262.Runtime.FunctionInvoke
