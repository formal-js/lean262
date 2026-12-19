import Ecma262.Runtime.IteratorConsumeAudit.Public
import Ecma262.Runtime.IteratorVisitAudit.Finite

namespace Checks.IteratorConsumeAudit
open Ecma262 Ecma262.Runtime
open IteratorConsumeAudit ReferenceRecords
open IteratorConstructors (Installed)
open IteratorTransformAudit (publicCall)
open ArrayFrom.Closing (record afterError)
open WeakConstructors (enter)
open StandardConstructors.Generic (readOwn)
open ReflectAudit.Order (Pop)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2200

variable {r : Realm} {h f : Heap} {o id pop value done fn err dest : ObjectId}

/-- A mutating iterator whose next is borrowed Array.prototype.pop.
Its first call yields NaN and its second call reports done. -/
private theorem ready (p : IteratorVisitAudit.Finite.Input r h o pop id value done fn) :
    method (ecmaDispatch r) o (.get (key "next") (.object o)) h h (.ok (.object pop)) := by
  have get : Runs (ecmaDispatch r) h (Runtime.get o (key "next")) h (.ok (.object pop)) :=
    readOwn (w := true) (e := true) (config := true) p.live rfl rfl rfl
  exact Conventions.method_iff.mp get

private def back (h : Heap) (stack : ContextStack) := {h with contexts := stack}

private theorem through (h : Heap) (o : ObjectId) (c : Cell) (stack : ContextStack) :
    back (h.set o c) stack = (back h stack).set o c := rfl

private theorem restored (h : Heap) (r : Realm) (fn : ObjectId) :
    back (enter h r fn) h.contexts = h := rfl

private theorem one (h : Heap) (r : Realm) (method : ObjectId) :
    IteratorVisitAudit.Finite.afterOne h o pop id value done =
    back (IteratorVisitAudit.Finite.afterOne (enter h r method) o pop id value done) h.contexts := by
  simp only [IteratorVisitAudit.Finite.afterOne,RegExpMatchAudit.Stack.popped,through,restored]

private theorem two (h : Heap) (r : Realm) (method : ObjectId) :
    IteratorVisitAudit.Finite.afterTwo h o pop id value done =
    back (IteratorVisitAudit.Finite.afterTwo (enter h r method) o pop id value done) h.contexts := by
  simp only [IteratorVisitAudit.Finite.afterTwo,RegExpMatchAudit.Stack.popped,through,←one]

theorem nan_hit (p : IteratorVisitAudit.Finite.Input r h o pop id value done fn) (live : Installed r h) :
    Runs (ecmaDispatch r) h (publicCall r Op.includes.member (.object o) [.number .nan])
      (IteratorVisitAudit.Finite.afterOne h o pop id value done) (.ok (.boolean true)) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .includes r)
  let q := p.entered method
  apply (public_iff live link).mpr
  refine ⟨IteratorVisitAudit.Finite.afterOne (enter h r method) o pop id value done,?_,one h r method⟩
  rw [algorithm]
  change includes (ecmaDispatch r) r (.object o) (.number .nan) .undefined _ _ _
  exact .inl ⟨_,record o pop true,.inl ⟨_,_,ready q,rfl,rfl⟩,
    Scan.found q.yield rfl (IteratorVisitAudit.normal_ok.mpr ⟨rfl,.inr ⟨_,q.closed⟩⟩)⟩

theorem skip_forever (p : IteratorVisitAudit.Finite.Input r h o pop id value done fn) (live : Installed r h) :
    Runs (ecmaDispatch r) h
      (publicCall r Op.includes.member (.object o) [.number .nan,.number (.inf false)])
      (IteratorVisitAudit.Finite.afterTwo h o pop id value done) (.ok (.boolean false)) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .includes r)
  let q := p.entered method
  apply (public_iff live link).mpr
  refine ⟨IteratorVisitAudit.Finite.afterTwo (enter h r method) o pop id value done,?_,two h r method⟩
  rw [algorithm]
  change includes (ecmaDispatch r) r (.object o) (.number .nan) (.number (.inf false)) _ _ _
  exact .inl ⟨_,record o pop true,.inl ⟨_,_,ready q,rfl,rfl⟩,
    Scan.more q.yield rfl (.done q.exhaust)⟩

theorem nan_join (p : IteratorVisitAudit.Finite.Input r h o pop id value done fn) (live : Installed r h) :
    Runs (ecmaDispatch r) h (publicCall r Op.join.member (.object o) [])
      (IteratorVisitAudit.Finite.afterTwo h o pop id value done) (.ok (.string (lit "NaN"))) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .join r)
  let q := p.entered method
  apply (public_iff live link).mpr
  refine ⟨IteratorVisitAudit.Finite.afterTwo (enter h r method) o pop id value done,?_,two h r method⟩
  rw [algorithm]
  change join (ecmaDispatch r) r (.object o) .undefined _ _ _
  apply join_result.mpr
  refine ⟨_,lit ",",_,_,[lit "NaN"],lit "NaN",⟨rfl,rfl⟩,ready q,
    .more q.yield ?_ (.done q.exhaust),rfl,rfl⟩
  rw [field,ite_eq_right (by simp),ArrayFrom.guarded_ok]
  let number : { s : JSString // Number.ToString .nan decimal s } := ⟨lit "NaN",rfl⟩
  exact .inl ⟨_,number,⟨rfl,_,rfl⟩,rfl,rfl⟩

def copied (r : Realm) (h : Heap) (dest : ObjectId) :=
  let c := ArrayInstances.initial r 0
  (h.set dest c).set dest (DestructuringAudit.Fresh.install c 0 0 (key "0") (.number .nan))

theorem nan_array (p : IteratorVisitAudit.Finite.Input r h o pop id value done fn) (live : Installed r h)
    (free : h.objects dest = none) :
    Runs (ecmaDispatch r) h (publicCall r Op.toArray.member (.object o) [])
      (copied r (IteratorVisitAudit.Finite.afterTwo h o pop id value done) dest) (.ok (.object dest)) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .toArray r)
  let q := p.entered method
  let b := IteratorVisitAudit.Finite.afterTwo (enter h r method) o pop id value done
  have ne : dest ≠ o := by rintro rfl; rw [p.live] at free; contradiction
  have available : b.objects dest = none := by
    simp only [b,IteratorVisitAudit.Finite.afterTwo,RegExpMatchAudit.Stack.popped,Heap.get_other _ _ _ _ ne,
      IteratorVisitAudit.Finite.kept ne]
    exact free
  apply (public_iff live link).mpr
  have eq : copied r (IteratorVisitAudit.Finite.afterTwo h o pop id value done) dest =
      back (copied r b dest) h.contexts := by
    simp only [copied,b,through,←two]
  refine ⟨copied r b dest,?_,eq⟩
  apply array_result.mpr
  refine ⟨_,_,_,_,_,_,ready q,.cons q.yield .nil,q.exhaust,?_,rfl⟩
  exact ⟨_,available,rfl,lit "0",rfl,rfl⟩

open IteratorVisitAudit.Identity (Source marked fixed_bind)

private theorem direct (s : Source r h o id pop) :
    ForOfAudit.fromObject (ecmaDispatch r) o h = success (record o id true) h := by
  rw [ForOfAudit.fromObject,fixed_bind (s.read (k := key "next") (v := .object id) rfl)]
  rfl

/-- On a match, the return method writes a length and returns a primitive.
Only after that mutation does this call allocate the TypeError. -/
theorem match_bad_return (s : Source r h o id pop) (live : Installed r h)
    (entry : Pop r h pop) (free : h.objects err = none) :
    Runs (ecmaDispatch r) h (publicCall r Op.includes.member (.object o) [.null])
      (afterError r (marked r h o id pop) err) (.error (.thrown (.object err))) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .includes r)
  apply (public_iff live link).mpr
  let a := enter h r method
  let b := marked r a o id pop
  have ne : err ≠ o := by rintro rfl; rw [s.live] at free; contradiction
  have space : b.objects err = none := (Heap.get_other _ _ _ _ ne).trans free
  let q := s.entered method
  refine ⟨b,afterError r b err,.fault .typeError,?_,⟨_,space,rfl,rfl⟩,rfl⟩
  change followed (ForOfAudit.fromObject _ _) (fun it =>
    Scan _ r it .null (some 0) 0) _ _ _
  rw [fixed_bind (direct q)]
  refine Scan.found (v := .null) (mid := a) ?_ rfl (IteratorVisitAudit.normal_error.mpr
    (.inr ⟨.undefined,q.return_pop (WeakConstructors.Entry.after entry rfl),by decide,rfl⟩))
  rw [q.yielded]; exact ⟨rfl,rfl⟩

/-- A string spelling a number is still an invalid skip argument.
Here the exception is present while cleanup executes, so the primitive
cleanup result cannot create a second error. -/
theorem bad_skip (s : Source r h o id pop) (live : Installed r h)
    (entry : Pop r h pop) (free : h.objects err = none) :
    Runs (ecmaDispatch r) h (publicCall r Op.includes.member (.object o) [.null,.string (lit "1")])
      (marked r (afterError r h err) o id pop) (.error (.thrown (.object err))) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .includes r)
  apply (public_iff live link).mpr
  let finish := marked r (afterError r (enter h r method) err) o id pop
  refine ⟨finish,finish,.thrown (.object err),?_,⟨rfl,rfl⟩,rfl⟩
  exact ⟨err,free,rfl,_,(s.entered method).after_fault (WeakConstructors.Entry.after entry rfl) free⟩

theorem bad_separator (s : Source r h o id pop) (live : Installed r h)
    (entry : Pop r h pop) (free : h.objects err = none) :
    Runs (ecmaDispatch r) h (publicCall r Op.join.member (.object o) [.symbol r.iteratorSymbol])
      (marked r (afterError r h err) o id pop) (.error (.thrown (.object err))) := by
  obtain ⟨method,link⟩ := live.methods _ (listed .join r)
  apply (public_iff live link).mpr
  let a := enter h r method
  let finish := marked r (afterError r a err) o id pop
  refine ⟨finish,finish,.thrown (.object err),?_,⟨rfl,rfl⟩,rfl⟩
  rw [algorithm,join_error]
  left
  change ArrayFrom.guarded _ _ _ (SubstitutionAudit.str _ _ (.symbol r.iteratorSymbol)) _ _ _
  apply conversion_error.mpr
  exact ⟨a,.fault .typeError,afterError r a err,.thrown (.object err),.ok (some .undefined),
    ⟨rfl,rfl⟩,⟨err,free,rfl,rfl⟩,
    (s.entered method).after_fault (WeakConstructors.Entry.after entry rfl) free,rfl⟩

private theorem stays {xs : List Value} (s : Source r h o id pop)
    (read : Reads (ecmaDispatch r) r (record o id true) h xs f) : f = h := by
  induction read with
  | nil => rfl
  | cons get _ ih =>
    rw [s.yielded] at get
    obtain ⟨rfl,_⟩ := get
    exact ih s

private theorem endless {xs : List JSString} {why : End} (s : Source r h o id pop)
    (trace : Trace (ecmaDispatch r) r (record o id true) h f xs why) : False := by
  induction trace with
  | done get | stepFailure get =>
    rw [s.yielded] at get; cases get.2
  | fieldFailure get bad =>
    rw [s.yielded] at get
    obtain ⟨rfl,eq⟩ := get
    cases eq
    cases bad.2
  | more get ok _ ih =>
    rw [s.yielded] at get
    obtain ⟨rfl,eq⟩ := get
    cases eq
    have same := ok.1
    subst_vars
    exact ih s

def inputs : Op → List Value
  | .includes => [.null,.number (.inf false)]
  | .join | .toArray => []

private theorem no_answer (s : Source r h o id pop) (op : Op) (out : Outcome Value) :
    ¬algorithm (ecmaDispatch r) r op (.object o) (inputs op) h f out := by
  cases op with
  | includes =>
    change ¬followed (ForOfAudit.fromObject _ _) (fun it => Scan _ r it .null none 0) _ _ _
    rw [fixed_bind (direct s),unbounded]
    rintro ⟨_,_,read,last⟩
    rw [stays s read,s.yielded] at last
    rcases last with ⟨get,_⟩|⟨_,get,_⟩ <;> cases get.2
  | join =>
    change ¬join _ _ (.object o) .undefined _ _ _
    rw [join,separator,ite_eq_left rfl,followed_success,fixed_bind (direct s),render]
    rintro ⟨_,_,_,trace,_⟩
    exact endless s trace
  | toArray =>
    rw [algorithm,toArray,fixed_bind (direct s)]
    rintro (⟨_,_,read,_⟩|⟨_,read,_⟩) <;>
      obtain ⟨_,_,prefixRead,last⟩ := collected.mp read <;>
      rw [stays s prefixRead,s.yielded] at last <;>
      rcases last with ⟨get,_⟩|⟨_,get,_⟩ <;> cases get.2

/-- The identity next method always yields null. The unbounded skip
never produces a match. No consumer can finish by inventing an end,
a partial array or a string overflow exception. -/
theorem no_completion (s : Source r h o id pop) (live : Installed r h) (op : Op)
    (out : Outcome Value) :
    ¬Runs (ecmaDispatch r) h (publicCall r op.member (.object o) (inputs op)) f out := by
  obtain ⟨method,link⟩ := live.methods _ (listed op r)
  rw [public_iff live link]
  cases out with
  | ok _ =>
    rintro ⟨_,act,_⟩
    exact no_answer (s.entered method) op _ act
  | error _ =>
    rintro ⟨_,_,_,act,_⟩
    exact no_answer (s.entered method) op _ act

/-- The largest possible accumulated string cannot have even a single
comma appended to it. This comparison uses the same fields for a step
error and for a conversion error immediately after that successful step. -/
theorem end_boundary {text : JSString} (full : text.val.length = 2^53 - 1) (e : Abrupt) :
    (units (lit ",") true [text] (.stepFailure e)).length < 2^53 ∧
    (units (lit ",") true [text] (.fieldFailure e)).length = 2^53 := by
  have comma : (lit ",").val.length = 1 := rfl
  simp only [units,IteratorConsumeAudit.before,ite_true,Bool.false_eq_true,ite_false,List.length_append,
    List.length_nil,comma,full]
  decide

theorem skip_boundary :
    IteratorFn.skipCount (.number .negZero) = .ok .negZero ∧
    IteratorFn.skipCount (.number (.ofInt (2^53 - 1))) = .ok (.ofInt (2^53 - 1)) ∧
    IteratorFn.skipCount (.number (.ofInt (2^53))) = .error .rangeError ∧
    IteratorFn.skipCount (.number (.inf true)) = .error .rangeError ∧
    IteratorFn.skipCount (.number .nan) = .error .typeError := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Checks.IteratorConsumeAudit
