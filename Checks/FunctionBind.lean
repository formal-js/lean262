import Ecma262.Runtime.FunctionBind
import Ecma262.Runtime.ReflectAuditOrdinary

namespace Ecma262.Runtime.FunctionBind.Checks
open ReferenceRecords
open FunctionPrototype (Installed publicCall)
open WeakConstructors (Entry enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {obj target getter fn : ObjectId}
local notation "dispatch" => ecmaDispatch r

/-- Regression for subtraction below zero. The caller supplies two
arguments after thisArg, one more than Function.prototype.call.length. -/
theorem saturated (ins : Installed r h) (space : h.objects obj = none)
    (recv a b : Value) :
    ∃ target, FunctionPrototype.Link r h .call target ∧
      Runs dispatch h (publicCall r .bind (.object target) [recv,a,b])
        (completeHeap h obj (fresh (some r.functionProto) false target recv [a,b])
          .zero (lit "bound call")) (.ok (.object obj)) := by
  obtain ⟨target,link⟩ := ins.methods .call
  refine ⟨_,link,(builtin ins link.2).mpr ⟨obj,lit "bound call",space,rfl,?_,rfl⟩⟩
  have zero : adjust 2 (.number (.ofInt 1)) = Number.zero := by decide +kernel
  change _ = completeHeap _ _ _ (adjust 2 (.number (.ofInt 1))) _
  rw [zero]
  rfl

theorem extremes (count : Nat) :
    adjust count (.number .nan) = .zero ∧
    adjust count (.number .negZero) = .zero ∧
    adjust count (.number (.inf true)) = .zero ∧
    adjust count (.number (.inf false)) = .inf false ∧
    adjust count (.bigint 100) = .zero :=
  ⟨clamps _ _ (by decide) (by change (0 : Int) ≤ _; omega),
    clamps _ _ (by decide) (by change (0 : Int) ≤ _; omega),rfl,rfl,rfl⟩

theorem fraction_and_rounding :
    adjust 1 (.number (.finite false ⟨1024*2^52 + 3*2^50,by decide⟩)) = .ofInt 2 ∧
    adjust 1 (.number (.ofInt (2^53 + 2))) = .ofInt (2^53) := by
  decide +kernel

def payload (target : ObjectId) : List Value :=
  [.object target,.string (lit "name"),.string (lit "late")]

def source (setter getter : ObjectId) : Cell :=
  {fresh none false setter .undefined [] with
    base := (Ordinary.create none).put lengthKey ⟨.accessor (some getter) none,false,true⟩}

def renamed (setter getter : ObjectId) : Cell :=
  let start := source setter getter
  {start with base := start.base.put (key "name") ⟨.data (.string (lit "late")) true,true,true⟩}

def callback (target fn : ObjectId) := fresh none false fn .undefined (payload target)

theorem property_update (live : h.objects target = some (source fn getter)) :
    Runs dispatch h (reflectMethod r .set (payload target))
      (h.set target (renamed fn getter)) (.ok (.boolean true)) := by
  change Runs _ _ (Reflect.set r (.object target) (.string (lit "name"))
    (.string (lit "late")) none) _ _
  apply Runs.bind_normal (ReflectAudit.simple_key (key "name") r)
  refine .step (response := .ok true) (h' := h.set target (renamed fn getter))
    (.invoke live (body := ordinarySet target (key "name") (.string (lit "late")) (.object target))
      rfl ?_) .done
  refine .step (.invoke live (body := .done none) rfl .done)
    (.step (.invoke live (body := .done none) rfl .done)
      (.step (.invoke live (body := .done none) rfl .done) ?_))
  exact .step (.invoke live (body := saveChange target (source fn getter) (true,(renamed fn getter).base))
    rfl (.step (.write live) .done)) .done

theorem changes (live : h.objects target = some (source fn getter))
    (get : h.objects getter = some (callback target fn))
    (setter : Entry r h fn (.reflect .set) (lit "set") 3 false) (count : Nat) :
    length dispatch target count h (h.set target (renamed fn getter)) (.ok .zero) := by
  have bound : Bound h getter fn .undefined (payload target) false := ⟨_,get,rfl,rfl,rfl,rfl⟩
  have act : Runs dispatch h (call (.object getter) (.object target) [])
      (h.set target (renamed fn getter)) (.ok (.boolean true)) := by
    rw [bound.call_iff,List.append_nil,setter.call_iff]
    exact withContext_restores _ h ((enter h r fn).set target (renamed fn getter)) _ _ _
      ((property_update (h := enter h r fn) live).expose_normal r)
  apply length_iff.mpr
  refine .inr (.inr ⟨h,⟨.accessor (some getter) none,false,true⟩,⟨_,_,live,rfl,.done⟩,
    .inr ⟨.boolean true,?_,rfl⟩⟩)
  exact ⟨_,ordinaryGet target lengthKey (.object target),live,rfl,
    .step (response := .ok (some (⟨.accessor (some getter) none,false,true⟩ : Property)))
      (.invoke live (body := .done (some (⟨.accessor (some getter) none,false,true⟩ : Property))) rfl .done) act⟩

/-- The length getter is a bound Reflect.set. It writes the target's
name and returns true, so the length is zero and the later Get must
observe the new name. Both the mutation and the bind metadata survive. -/
theorem reentrant (ins : Installed r h) (reflect : ReflectAudit.Installed r h) :
    ∃ fn, ReflectAudit.Link r h .set fn ∧
    ∀ target getter obj, h.objects target = some (source fn getter) →
      h.objects getter = some (callback target fn) → h.objects obj = none →
      let start := fresh none false target .null []
      let changed := (h.set obj start).set target (renamed fn getter)
      let result := (changed.set obj (sized start .zero)).set obj
        (named (sized start .zero) (lit "bound late"))
      Runs dispatch h (publicCall r .bind (.object target) [.null]) result (.ok (.object obj)) := by
  obtain ⟨setter,link⟩ := reflect.methods .set
  refine ⟨setter,link,?_⟩
  intro t g obj live getter free start changed result
  obtain ⟨fn,_,seen⟩ := installed (initial := r) (host := {}) (opts := {}) (policy := none)
    ins (.object t) [.null]
  apply (seen _ _).mpr
  let entered := enter h r fn
  let allocated := entered.set obj start
  let modified := allocated.set t (renamed setter g)
  let sizedHeap := modified.set obj (sized start .zero)
  let done := sizedHeap.set obj (named (sized start .zero) (lit "bound late"))
  have target_ne : t ≠ obj := by rintro rfl; rw [live] at free; contradiction
  have getter_ne : g ≠ obj := by rintro rfl; rw [getter] at free; contradiction
  have setter_ne : setter ≠ obj := by
    obtain ⟨_,present,_⟩ := link.2.live
    rintro rfl; rw [present] at free; contradiction
  have allocatedTarget : allocated.objects t = some (source setter g) :=
    (Heap.get_other _ _ _ _ target_ne).trans live
  have allocatedGetter : allocated.objects g = some (callback t setter) :=
    (Heap.get_other _ _ _ _ getter_ne).trans getter
  have entry : Entry r allocated setter (.reflect .set) (lit "set") 3 false :=
    link.2.after (Heap.get_other _ _ _ _ setter_ne)
  have created : Created dispatch t .null [] entered allocated obj none false :=
    ⟨entered,_,⟨_,.done none,live,rfl,.done⟩,live,rfl,free,rfl⟩
  have original : modified.objects obj = some start :=
    (Heap.get_other _ _ _ _ (Ne.symm target_ne)).trans (Heap.get_set ..)
  have current : sizedHeap.objects t = some (renamed setter g) :=
    (Heap.get_other _ _ _ _ target_ne).trans (Heap.get_set ..)
  have observe : name dispatch t sizedHeap sizedHeap (.ok (.string (lit "late"))) := by
    have plain : Conventional (renamed setter g) := .inr (.inr ⟨_,_,_,rfl,rfl⟩)
    exact (plain.data (k := key "name") (v := .string (lit "late")) current
      ⟨true,true,true,rfl⟩).mpr ⟨rfl,rfl⟩
  have story : Trace dispatch t .null [] entered done (.ok (.object obj)) :=
    .returned created (changes allocatedTarget allocatedGetter entry 0) original observe
      (Heap.get_set ..) (s := lit "bound late") rfl
  refine ⟨done,?_,rfl⟩
  rw [← run_bind_function]
  exact story.run live rfl

def abruptSource (setter : ObjectId) : Cell :=
  {fresh none false setter .undefined [] with
    base := (Ordinary.create none).put (key "name") ⟨.accessor (some setter) none,false,true⟩}

/-- Name lookup calls Reflect.set with no arguments. Its TypeError
escapes bind without allocating a second error or naming the partially
initialized object. The length write has already occurred. -/
theorem abrupt_name (ins : Installed r h) (reflect : ReflectAudit.Installed r h) :
    ∃ setter, ReflectAudit.Link r h .set setter ∧
    ∀ target obj err, h.objects target = some (abruptSource setter) →
      h.objects obj = none → h.objects err = none → obj ≠ err →
      let start := fresh none false target .undefined []
      let measured := (h.set obj start).set obj (sized start .zero)
      Runs dispatch h (publicCall r .bind (.object target) [])
        (measured.set err (errorCell (r.errorProto (.native .typeError))))
        (.error (.thrown (.object err))) := by
  obtain ⟨setter,link⟩ := reflect.methods .set
  refine ⟨setter,link,?_⟩
  intro t obj err live free available distinct start measured
  obtain ⟨fn,_,seen⟩ := installed (initial := r) (opts := {}) (host := {}) (policy := none)
    ins (.object t) []
  apply (seen _ _).mpr
  let entered := enter h r fn
  let allocated := entered.set obj start
  let sizedHeap := allocated.set obj (sized start .zero)
  let last := sizedHeap.set err (errorCell (r.errorProto (.native .typeError)))
  have ne : t ≠ obj := by rintro rfl; rw [live] at free; contradiction
  have other : setter ≠ obj := by
    obtain ⟨_,present,_⟩ := link.2.live
    rintro rfl; rw [present] at free; contradiction
  have same (i) (diff : i ≠ obj) : sizedHeap.objects i = h.objects i :=
    (Heap.get_other _ _ _ _ diff).trans (Heap.get_other _ _ _ _ diff)
  have entry := link.2.after (same _ other)
  have present : allocated.objects t = some (abruptSource setter) :=
    (Heap.get_other _ _ _ _ ne).trans live
  have old : sizedHeap.objects t = some (abruptSource setter) := (same _ ne).trans live
  have space : sizedHeap.objects err = none := (same _ distinct.symm).trans available
  have created : Created dispatch t .undefined [] entered allocated obj none false :=
    ⟨entered,_,⟨_,.done none,live,rfl,.done⟩,live,rfl,free,rfl⟩
  have measuredZero : length dispatch t 0 allocated allocated (.ok .zero) :=
    length_iff.mpr (.inr (.inl ⟨⟨_,.done none,present,rfl,.done⟩,rfl⟩))
  have missing : Runs dispatch sizedHeap (call (.object setter) (.object t) [])
      last (.error (.thrown (.object err))) := by
    rw [entry.call_iff]
    exact withContext_restores _ sizedHeap
      ((enter sizedHeap r setter).set err (errorCell (r.errorProto (.native .typeError)))) _ _ _
      (Runs.expose_fault r (kind := .typeError) .done space)
  have observe : name dispatch t sizedHeap last (.error (.thrown (.object err))) :=
    ⟨_,ordinaryGet t (key "name") (.object t),old,rfl,
      .step (response := .ok (some (⟨.accessor (some setter) none,false,true⟩ : Property)))
        (.invoke old (body := .done (some (⟨.accessor (some setter) none,false,true⟩ : Property)))
          rfl .done) missing⟩
  have story : Trace dispatch t .undefined [] entered last (.error (.thrown (.object err))) :=
    .lookup created measuredZero created.live observe
  refine ⟨last,last,.thrown (.object err),?_,⟨rfl,rfl⟩,rfl⟩
  rw [← run_bind_function]
  exact story.run live rfl

theorem nested (inner outer external : ObjectId) (receiver thisA thisB x y z : Value)
    (a : Bound h inner target thisA [x] true) (b : Bound h outer inner thisB [y] true)
    (other : external ≠ outer) (different : external ≠ inner) (final : Heap)
    (out : Outcome Value) (answer : Outcome ObjectId) :
    (Runs dispatch h (call (.object outer) receiver [z]) final out ↔
      Runs dispatch h (call (.object target) thisA [x,y,z]) final out) ∧
    (Runs dispatch h (construct outer [z]) final answer ↔
      Runs dispatch h (construct target [x,y,z] (some target)) final answer) ∧
    (Runs dispatch h (construct outer [z] (some external)) final answer ↔
      Runs dispatch h (construct target [x,y,z] (some external)) final answer) := by
  constructor
  · rw [b.call_iff,a.call_iff]; rfl
  constructor
  · rw [b.construct_iff,a.construct_iff]
    simp [substitute]
  · rw [b.construct_iff,a.construct_iff]
    simp [substitute,other,different]

/-- A representable name that leaves insufficient room for "bound ".
The pinned algorithm gives no abrupt branch for this concatenation. -/
def maximal : JSString :=
  ⟨List.replicate (2^53 - 1) 97,by rw [List.length_replicate]; decide⟩

def longTarget (fn : ObjectId) : Cell :=
  named (sized (fresh none false fn .undefined []) .zero) maximal

theorem prefix_limit (live : h.objects target = some (longTarget fn)) (final : Heap)
    (out : Outcome Value) :
    ¬ Runs dispatch h (functionBind (.object target) .null []) final out := by
  have plain : Plain (longTarget fn) (.number .zero) (.string maximal) :=
    ⟨.inr (.inr ⟨_,_,_,rfl,rfl⟩),rfl,⟨_,_,_,rfl⟩,⟨_,_,_,rfl⟩⟩
  apply plain.unrepresentable live
  simp only [rawName,maximal,List.length_replicate]
  decide

end Ecma262.Runtime.FunctionBind.Checks
