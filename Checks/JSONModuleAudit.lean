import Ecma262.Runtime.JSONModuleAudit

namespace Checks.JSONModuleAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Ecma262.Runtime.JSONModuleAudit Ecma262.Runtime.PromiseAudit.States

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r : Realm} {h : Heap} {m : ModuleId} {env : EnvId} {i j k : Nat}
  {opts : ScriptSyntax.Options} {δ : Dispatch}

/-- A Script with a trailing comma would be legal outside ParseJSON. -/
theorem malformed (err : ObjectId) (fresh : h.objects err = none) :
    let s := lit "[null,]"
    (∀ final out, Runs δ h (parseJSONModule r s) final out ↔
      final = h ∧ out = .error (.fault .syntaxError)) ∧
    Runs δ h (exposeThrow r (parseJSONModule r s))
      (h.set err (errorCell (r.errorProto (.native .syntaxError)))) (.error (.thrown (.object err))) := by
  intro s
  have invalidText : ¬JSONText.Text (UTF16.stringToCodePoints s) :=
    (JSONText.rejected r.options.roundUp _).mp rfl
  refine ⟨fun final out => ?_,invalid_throw invalidText fresh⟩
  rw [invalid invalidText]
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

def duplicate := lit "{\"__proto__\":null,\"\\u005f_proto__\":true}"
def base (r : Realm) := Ordinary.create (some r.objectProto)
def first (r : Realm) := (base r).put (key "__proto__") ⟨.data .null true,true,true⟩
def last (r : Realm) := (first r).put (key "__proto__") ⟨.data (.boolean true) true,true,true⟩

def materialized (h : Heap) (o : ObjectId) (r : Realm) :=
  ((h.set o {base := base r}).set o {base := first r}).set o {base := last r}

theorem untouched (obj o : ObjectId) (ne : obj ≠ o) :
    (materialized h o r).objects obj = h.objects obj :=
  (Heap.get_other _ _ _ _ ne).trans ((Heap.get_other _ _ _ _ ne).trans (Heap.get_other _ _ _ _ ne))

private theorem parsed_object (o : ObjectId) (fresh : h.objects o = none)
    (blank : h.modules m = none) :
    Runs (ecmaDispatch r opts) h (parseJSONModule r duplicate)
      ((materialized h o r).setModule m (record r (.object o) (some duplicate))) (.ok m) := by
  let a := h.set o {base := base r}
  let b := a.set o {base := first r}
  let c := b.set o {base := last r}
  have aHere : a.objects o = some {base := base r} := Heap.get_set ..
  have bHere : b.objects o = some {base := first r} := Heap.get_set ..
  refine .step (.alloc fresh) ?_
  refine .step (.invoke aHere (body := saveChange o {base := base r} (true,first r)) rfl
    (.step (.write aHere) .done)) ?_
  refine .step (.invoke bHere (body := saveChange o {base := first r} (true,last r)) rfl
    (.step (.write bHere) .done)) ?_
  exact (save_iff (h := c) (s := duplicate) (r := r) (v := .object o)).mpr ⟨m,blank,rfl,rfl⟩

/-- A repeated key decoded through an escape stays an ordinary data
property. The namespace read returns that original object, including
its prototype and the last value. The promises are both already fulfilled. -/
theorem duplicate_default (opts : ScriptSyntax.Options)
    (promise : PromiseAudit.Installed r h i) (space : RealmStages.Clear ⟨h,k⟩)
    (free : vacant h j) (fresh : h.envs env = none) (blank : h.modules m = none) :
    let o : ObjectId := ⟨k⟩
    let x := record r (.object o) (some duplicate)
    let saved := (materialized h o r).setModule m x
    Runs (ecmaDispatch r opts) h (parseJSONModule r duplicate) saved (.ok m) ∧
    ∃ loaded ready final, Execution r opts saved m x env (.object o) (k+1) j loaded ready final ∧
      final.objects o = some {base := last r} ∧ (last r).prototype = some r.objectProto ∧
      (last r).own (key "__proto__") = some ⟨.data (.boolean true) true,true,true⟩ := by
  intro o x saved
  have empty : h.objects o = none := space _ (Nat.le_refl k)
  have preserve : Extends h saved := by
    refine ⟨?_,fun _ _ live => live⟩
    intro obj cell live
    have ne : obj ≠ o := by rintro rfl; rw [empty] at live; contradiction
    exact (untouched obj o ne).trans live
  have more : RealmStages.Clear ⟨saved,k+1⟩ := by
    intro obj high
    have ne : obj ≠ o := by rintro rfl; exact Nat.not_succ_le_self _ high
    exact (untouched obj o ne).trans (space _ (Nat.le_of_succ_le high))
  have seen : saved.modules m = some x := get_set ..
  obtain ⟨loaded,ready,final,execution⟩ := execute_default seen (v := .object o) rfl
    fresh (preserve.installed promise) more (j := j) free opts
  have live : saved.objects o = some {base := last r} := Heap.get_set ..
  exact ⟨parsed_object o empty blank,_,_,_,execution,execution.objects.1 _ _ live,rfl,rfl⟩

/-- Loading and evaluation can occur in a different realm from the one
that parsed the module. The binding belongs to the original realm, but
the fulfilled evaluation promise has the caller's intrinsic prototype. -/
theorem cross_realm {caller : Realm} (different : caller.promiseProto ≠ r.promiseProto)
    (opts : ScriptSyntax.Options) (promise : PromiseAudit.Installed caller h i)
    (space : RealmStages.Clear ⟨h,k⟩) (free : vacant h j)
    (fresh : h.envs env = none) (blank : h.modules m = none) :
    let source := lit " \n-0.00e+4\t"
    let x := record r (.number .negZero) (some source)
    let saved := h.setModule m x
    Runs (ecmaDispatch r opts) h (parseJSONModule r source) saved (.ok m) ∧
    ∃ loaded ready final cell,
      Execution caller opts saved m x env (.number .negZero) k j loaded ready final ∧
      final.envs env = some (binding r (.number .negZero)) ∧
      final.objects ⟨k+4+1⟩ = some cell ∧ cell.base.prototype = some caller.promiseProto ∧
      cell.base.prototype ≠ some r.promiseProto := by
  intro source x saved
  have made : Runs (ecmaDispatch r opts) h (parseJSONModule r source) saved (.ok m) :=
    (save_iff (r := r) (s := source) (v := .number .negZero)).mpr ⟨m,blank,rfl,rfl⟩
  have seen : saved.modules m = some x := get_set ..
  have keep : Extends h saved := ⟨fun _ _ live => live,fun _ _ live => live⟩
  obtain ⟨_,_,_,exec⟩ := execute_default seen (v := .number .negZero) rfl fresh
    (keep.installed promise) (k := k) space (j := j) free opts
  exact ⟨made,_,_,_,_,exec,exec.slot,exec.evaluation.cell,rfl,fun eq => different (Option.some.inj eq)⟩

end Checks.JSONModuleAudit
