module

public import Ecma262.Runtime.ProxyAudit.Routing
public import Ecma262.Runtime.ArrayFrom.Public

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open WeakConstructors (enter)
local notation "dispatch" => ecmaDispatch caller opts host policy

/-- IsArray on primitive values and all standard object flavours. The
proxy branch follows its target, never its handler. The two kinds
that use special routing require the absence of typed array slots. -/
inductive Classification (heap : Heap) : Value → Outcome Bool → Prop where
  | primitive {x : Value} (value : x.kind ≠ .object) : Classification heap x (.ok false)
  | array {p : ObjectId} (found : heap.objects p = some c)
      (kind : c.flavor = .array) (bare : c.typedArray = none) :
      Classification heap (.object p) (.ok true)
  | other {p : ObjectId} (found : heap.objects p = some c)
      (different : c.flavor ≠ .array) (ordinary : ∀ pair, c.flavor ≠ .proxy pair) :
      Classification heap (.object p) (.ok false)
  | revoked {p : ObjectId} (found : heap.objects p = some c)
      (kind : c.flavor = .proxy none) (bare : c.typedArray = none) :
      Classification heap (.object p) (.error (.fault .typeError))
  | proxy {p target : ObjectId} (found : heap.objects p = some c)
      (kind : c.flavor = .proxy (some (target,handler))) (bare : c.typedArray = none)
      (targetTest : Classification heap (.object target) result) :
      Classification heap (.object p) result

theorem Classification.entered (answer : Classification h v result) :
    Classification (enter h r fn) v result := by
  induction answer with
  | primitive p => exact .primitive p
  | array live tag bare => exact .array live tag bare
  | other live tag bare => exact .other live tag bare
  | revoked live tag bare => exact .revoked live tag bare
  | proxy live tag bare _ ih => exact .proxy live tag bare ih

theorem Classification.exact (answer : Classification h v result) :
    Runs dispatch h (isArray v) final out ↔ final = h ∧ out = result := by
  induction answer with
  | @primitive x p => cases x <;> first | exact ArrayInstances.done_iff | exact False.elim (p rfl)
  | array live tag bare =>
    rw [isArray,StringInstances.invoke_iff live (p := .done true) (by
      simp [ecmaDispatch,runtimeDispatch,tag,bare,objectDispatch,arrayBody])]
    exact ArrayInstances.done_iff
  | revoked live tag bare => exact ProxyAudit.post_array live tag bare
  | proxy live tag bare _ ih =>
    have active := ProxyAudit.Active.mk ⟨_,live,tag,bare⟩
    exact active.isArray.trans ih
  | @other c p live different ordinary =>
    rw [isArray,StringInstances.invoke_iff live (p := .done false) ?_]
    · exact ArrayInstances.done_iff
    cases tag : c.flavor with
    | array => contradiction
    | proxy pair => exact False.elim (ordinary pair tag)
    | _ =>
      cases plain : c.typedArray <;>
        simp only [ecmaDispatch,runtimeDispatch,tag,plain,Option.isSome_some,
          Option.isSome_none,Bool.false_eq_true,ite_false,ite_true,objectDispatch] <;> rfl

theorem Installed.classify (ins : Installed r h) (yes : Classification h v (.ok b)) :
    Runs dispatch h (publicCall r (lit "isArray") recv (v :: args)) final out ↔
      final = h ∧ out = .ok (.boolean b) := by
  obtain ⟨fn,link⟩ := ins.methods .isArray
  rw [ins.isArray link]
  have body : test dispatch v (enter h r fn) =
      fun f ans => f = enter h r fn ∧ ans = .ok b := by
    rw [← run_test]
    funext f ans
    exact propext yes.entered.exact
  cases out with
  | ok value =>
    simp only [ArrayPublic.observe,isArrayEffect,show argument (v :: args) 0 = v from rfl,followed_ok,
      body,success]
    constructor
    · rintro ⟨_,⟨_,_,⟨rfl,eq⟩,rfl,eq'⟩,back⟩
      cases eq
      exact ⟨back,eq'⟩
    · rintro ⟨rfl,eq⟩; cases eq
      exact ⟨_,⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩
  | error e =>
    simp [ArrayPublic.observe,isArrayEffect,show argument (v :: args) 0 = v from rfl,followed_error,
      body,success]

theorem Installed.revoked (ins : Installed r h)
    (error : Classification h v (.error (.fault .typeError))) :
    Runs dispatch h (publicCall r (lit "isArray") recv (v :: args)) final out ↔
      ∃ err, h.objects err = none ∧
        final = h.set err (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object err)) := by
  obtain ⟨fn,link⟩ := ins.methods .isArray
  rw [ins.isArray link]
  have body : test dispatch v (enter h r fn) =
      fun f ans => f = enter h r fn ∧ ans = .error (.fault .typeError) := by
    rw [← run_test]
    funext f ans
    exact propext error.entered.exact
  cases out with
  | ok value =>
    simp [ArrayPublic.observe,isArrayEffect,show argument (v :: args) 0 = v from rfl,followed_ok,body]
  | error e =>
    simp only [ArrayPublic.observe,isArrayEffect,show argument (v :: args) 0 = v from rfl,followed_error,
      body,reduceCtorEq,and_false,false_and,exists_false,or_false]
    constructor
    · rintro ⟨_,_,_,⟨rfl,eq⟩,pub,back⟩
      cases eq
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨_,free,back,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩; cases eq
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.ArrayFrom
