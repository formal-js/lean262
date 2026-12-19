import Checks.ArrayMethods
import Ecma262.Runtime.Sort
namespace Checks.Sort
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Sort

variable {δ : Dispatch} {obj : ObjectId} {cmp : Comparison} {items : List Value}
  {start h h' : Heap} {mode : Bool} {history : List (Event items.length)}
  {π : Permutation items.length} {f : Table} {policy : Policy}

/-- A modification report always witnesses an execution of the actual program. -/
theorem modified_runs {p : Program α} {out : Outcome α} (report : Modified δ obj h p h' out) :
    Runs δ h p h' out := by
  induction report using Modified.rec
    (motive_2 := fun h₀ s body h₁ result _ => Repeats δ h₀ s body h₁ result)
    (motive_3 := fun h₀ ctx cap task h₁ _ => AsyncRun δ h₀ ctx cap task h₁)
    (motive_4 := fun h₀ p h₁ i k _ => Suspends δ h₀ p h₁ i k) with
  | afterSave fresh _ ih => exact .saveGenerator fresh ih
  | saved fresh _ ih => exact .saveGenerator fresh ih
  | inGeneratorFinish found _ tail ih => exact .step (.generatorFinish found ih) tail
  | inGeneratorPause found _ stack tail ih => exact .step (.generatorPause found ih stack) tail
  | inAsync _ tail ih => exact .startAsync ih tail
  | afterAsync run _ ih => exact .startAsync run ih
  | inResume found _ tail ih => exact .step (.resumeAsync found ih) tail
  | body _ settled ih => exact .finish ih settled
  | settle run _ ih => exact .finish run ih
  | suspend _ top fresh ih => exact .wait ih top fresh
  | command _ tail ih =>
    cases ih with
    | step op done => cases done; exact .step op tail
  | afterCommand cmd _ ih => exact .step cmd ih
  | nested _ tail ih => exact .nested ih tail
  | afterNested run _ ih => exact .nested run ih
  | beforeWait _ tail ih => exact .afterLoop ih tail
  | pastLoop steps _ ih => exact .afterLoop steps ih
  | duringLoop _ ih => exact .inLoop ih
  | earlier _ tail ih => exact .nextIteration ih tail
  | following run _ ih => exact .nextIteration run ih
  | changed cmd _ tail => exact .step cmd tail
  | inMethod found body _ tail ih => exact .step (.invoke found body ih) tail
  | inResizeBuffer _ allowed tail ih => exact .step (.resizeBuffer ih allowed) tail
  | inGrowBuffer _ allowed tail ih => exact .step (.growBuffer ih allowed) tail
  | inHost _ consistent valid tail ih => exact .step (.hostEnsure ih consistent valid) tail
  | inMakeCallback _ tail ih => exact .step (.makeJobCallback ih) tail
  | inEnterCallback _ tail ih => exact .step (.enterJobCallback ih) tail
  | inLeaveCallback _ tail ih => exact .step (.leaveJobCallback ih) tail
  | inDebugger _ tail ih => exact .step (.debugAction ih) tail
  | inCompile _ valid tail ih => exact .step (.ensureCompile ih valid) tail
  | inModuleLoad _ tail ih => exact .step (.hostLoadImportedModule ih) tail
  | inGetMeta _ tail ih => exact .step (.getImportMetaProperties ih) tail
  | inFinalizeMeta _ tail ih => exact .step (.finalizeImportMeta ih) tail
  | inSynthetic defined _ tail ih => exact .step (.syntheticSteps defined ih) tail
  | inEval defined _ tail ih => exact .step (.directEval defined ih) tail
  | later cmd _ ih => exact .step cmd ih
  | inLoop _ tail ih => exact .loop ih tail
  | afterLoop loop _ ih => exact .loop loop ih
  | stop _ ih => exact .stop ih
  | abrupt _ ih => exact .abrupt ih
  | first _ tail ih => exact .more ih tail
  | tailChange step _ ih => exact .more step ih

theorem stable_when_consistent (order : Allowed δ obj cmp items start mode history π)
    (cf : Consistent δ obj cmp items start f)
    (fixed : mode = true → ¬variableStrings items history) : Stable items f π := by
  cases order with
  | inconsistent bad => exact False.elim (bad ⟨f,cf.toCompatible⟩)
  | partialTable _ _ proof => exact proof f cf.toCompatible
  | changing isDefault varies => exact False.elim (fixed isDefault varies)
  | @stable g cg ordered =>
    have agree (i j : Fin items.length) : f (items.get i) (items.get j) = g (items.get i) (items.get j) := by
      obtain ⟨after,obs,run⟩ := cf.total start .initial _ (items.get_mem i) _ (items.get_mem j)
      obtain ⟨a,ha,fa⟩ := cf.returns _ .initial _ (items.get_mem i) _ (items.get_mem j) _ _ run
      obtain ⟨b,hb,gb⟩ := cg.returns _ .initial _ (items.get_mem i) _ (items.get_mem j) _ _ run
      cases ha
      cases hb
      exact fa.symm.trans gb
    constructor
    · intro i j negative
      rw [agree] at negative
      exact ordered.before _ _ negative
    · intro i j lt same
      rw [agree] at same
      exact ordered.tied _ _ lt same

theorem scheduled_permutation {result : Outcome (List Value)}
    (run : Schedule δ policy obj cmp items start mode h history h' result) :
    ∀ out, result = .ok out → ∃ final π,
      out = permute items π ∧ Allowed δ obj cmp items start mode final π := by
  induction run with
  | finish _ legal =>
    intro out eq
    cases eq
    exact ⟨_,_,rfl,legal⟩
  | abrupt => intro _ eq; cases eq
  | next _ _ _ ih => exact ih

theorem scheduled_length (run : Schedule δ policy obj cmp items start mode h history h' (.ok out)) :
    out.length = items.length := by
  obtain ⟨_,π,rfl,_⟩ := scheduled_permutation run _ rfl
  exact permute_length _ π

theorem compare_projection (r : Realm) (x y c : Value)
    (exec : Runs δ h (compareObserved r c x y) h' (.ok obs)) :
    Runs δ h (compareArrayElements r x y c) h' (.ok obs.number) :=
  Runs.bind_normal exec .done

theorem compare_abrupt (r : Realm) (x y c : Value)
    (exec : Runs δ h (compareObserved r c x y) h' (.error err)) :
    Runs δ h (compareArrayElements r x y c) h' (.error err) :=
  Runs.bind_abrupt exec

theorem undefined_greater (r : Realm) (c : Value) :
    compareArrayElements r .undefined (.object obj) c = .done .one := rfl

theorem defaults_compare_utf16 (r : Realm) :
    compareArrayElements r (.string (lit "12")) (.string (lit "2")) .undefined =
      .done Number.one.unaryMinus := rfl

theorem bad_comparator_before_receiver (r : Realm) (m : Mode) (recv : Value) :
    prepare r m recv .null = .raise .typeError := rfl

/-- The default comparison of null and the string "null" always ties,
despite these values being distinct. -/
def ties : List Value := [.null,.string (lit "null")]
def tieObservation : Observation := ⟨.zero,some (lit "null",lit "null")⟩

theorem tie_result (r : Realm) (x y : Value) (hx : x ∈ ties) (hy : y ∈ ties) :
    compareObserved r .undefined x y = .done tieObservation := by
  simp [ties] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

theorem tie_consistent (r : Realm) :
    Consistent δ obj (compareObserved r .undefined) ties start (fun _ _ => .zero) := by
  constructor
  · constructor
    · constructor
      · intros; decide
      · intros; rfl
      · intros; rfl
      · intros; rfl
      · intros; assumption
      · intros; assumption
    · intro h reach x hx y hy after result exec
      rw [tie_result _ _ _ hx hy] at exec
      cases exec
      exact ⟨_,rfl,rfl⟩
    · intro h reach x hx y hy target chain after result report
      rw [tie_result _ _ _ hx hy] at report
      cases report
  · intro h reach x hx y hy
    rw [tie_result _ _ _ hx hy]
    exact ⟨_,_,.done⟩

def swap : Permutation ties.length where
  position i := ⟨1-i.val,by change 1-i.val < 2; omega⟩
  original i := ⟨1-i.val,by change 1-i.val < 2; omega⟩
  left := by intro i; apply Fin.ext; have hi : i.val < 2 := i.isLt; simp; omega
  right := by intro i; apply Fin.ext; have hi : i.val < 2 := i.isLt; simp; omega

theorem cannot_swap_ties (r : Realm) :
    ¬ Allowed δ obj (compareObserved r .undefined) ties start true [] swap := by
  intro order
  have stable := stable_when_consistent order (tie_consistent r) (by simp [variableStrings,observedString])
  have bad := stable.tied ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide) rfl
  exact (by decide : ¬ swap.position ⟨0,by decide⟩ < swap.position ⟨1,by decide⟩) bad

def askTwice : Policy where
  next _ xs _ past :=
    if ok : 1 < xs.length then
      if past.length < 2 then .compare ⟨0,by omega⟩ ⟨1,ok⟩ else .finish (.identity _)
    else .finish (.identity _)

def revoker (target : Option ObjectId) : Cell :=
  {base := Ordinary.create none,flavor := .revoker target, callable := true}

def proxy (pair : Option (ObjectId × ObjectId)) : Cell :=
  {base := Ordinary.create none,flavor := .proxy pair}

variable {cb target handler : ObjectId} (r : Realm) (live : h.objects cb = some (revoker (some obj)))
  (pair : h.objects obj = some (proxy (some (target,handler)))) (ne : obj ≠ cb)

def revoked (h : Heap) (cb obj : ObjectId) := (h.set cb (revoker none)).set obj (proxy none)

include live pair ne in
theorem first_modifies :
    Modified (objectDispatch r) obj h
      (compareObserved r (.object cb) .null (.string (lit "null")))
      (revoked h cb obj) (.ok ⟨.zero,none⟩) := by
  have after : (h.set cb (revoker none)).objects obj = some (proxy (some (target,handler))) := by
    rw [Heap.get_other _ _ _ _ ne,pair]
  have different : h.objects obj ≠ (revoked h cb obj).objects obj := by
    rw [pair,revoked,Heap.get_set]
    intro eq
    have clash := congrArg Cell.flavor (Option.some.inj eq)
    cases clash
  refine .later (.read live) ?_
  refine .changed (.invoke live (body := revoke cb (revoker (some obj)) (some obj)) rfl
    (.step (.write live) (.step (.read after) (.step (.write after) .done)))) different ?_
  exact .done

include live pair ne in
theorem second_observes_revocation :
    Schedule (objectDispatch r) askTwice obj (compareObserved r (.object cb)) ties h false
      h [] (revoked h cb obj) (.ok (permute ties (.identity _))) := by
  let final := revoked h cb obj
  have after : final.objects cb = some (revoker none) := by
    unfold final revoked
    rw [Heap.get_other _ _ _ _ ne.symm,Heap.get_set]
  have second : Runs (objectDispatch r) final
      (compareObserved r (.object cb) .null (.string (lit "null")))
      final (.ok ⟨.zero,none⟩) := by
    refine .step (.read after) ?_
    exact .step (.invoke after (body := .done .undefined) rfl .done) .done
  have changed := first_modifies r live pair ne
  refine .next (i := ⟨0,by decide⟩) (j := ⟨1,by decide⟩) rfl (modified_runs changed) ?_
  refine .next (i := ⟨0,by decide⟩) (j := ⟨1,by decide⟩) rfl second ?_
  refine .finish rfl (.inconsistent ?_)
  rintro ⟨table,ok⟩
  exact ok.preserves _ .initial .null (by simp [ties]) (.string (lit "null")) (by simp [ties])
    obj .self _ _ changed

/-- A default-comparison conversion of a Symbol throws. The policy would
otherwise schedule another comparison. -/
theorem symbol_stops_immediately (id : SymbolId) :
    Schedule δ askTwice obj (compareObserved r .undefined) [.symbol id,.null] h true
      h [] h (.error (.fault .typeError)) := by
  exact .abrupt (i := ⟨0,by simp⟩) (j := ⟨1,by simp⟩) rfl .done

open Checks.ArrayMethods
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

variable (source : h.objects obj = some sparse)

include source in
theorem sort_skips (r : Realm) :
    Runs (objectDispatch r) h (collect obj 1 Mode.inPlace.holes) h (.ok []) := by
  simp only [collect, Std.Legacy.Range.forIn_eq_forIn_range']
  refine .step (.format zero_string) ?_
  refine .step (no_zero r source) ?_
  exact .done

include source in
theorem toSorted_reads (r : Realm) :
    Runs (objectDispatch r) h (collect obj 1 Mode.copy.holes) h (.ok [.undefined]) := by
  simp only [collect, Std.Legacy.Range.forIn_eq_forIn_range']
  refine .step (.format zero_string) ?_
  refine .step (read_zero r source) ?_
  exact .done

theorem empty_legal :
    Allowed δ obj cmp [] start mode [] (.identity _) := by
  refine .stable (f := fun _ _ => .zero) ?_ ?_
  · constructor
    · constructor
      · constructor <;> simp
      · simp
      · simp
    · simp
  · constructor <;> intro i <;> exact Fin.elim0 i

include source in
/-- Array.prototype.sort returns a receiver of length 1 before reading
any indexed property. The sparse array is neither queried nor written. -/
theorem sort_sparse (r : Realm) :
    ArraySort (objectDispatch r) askTwice r (.object obj) .undefined h h (.ok (.object obj)) := by
  have init : Runs (objectDispatch r) h (prepare r .inPlace (.object obj) .undefined)
      h (.ok ⟨obj,1,obj⟩) := by
    simp only [prepare, ne_eq, not_true_eq_false, ↓reduceIte, lengthOfArrayLike, bind,
      toObject,Program.done,Program.bind,Runtime.get,invoke,Program.issue]
    refine .step (length_one r source) ?_
    simp only [Program.bind,one_length]
    exact .done
  exact .early init rfl

/-- Every Array.prototype.sort run whose preparation reports a length of
at most 1 either fails during preparation or returns the receiver at the
end of preparation. No indexed property is read or written. -/
theorem short_receiver {r : Realm} {recv comparator : Value} {out : Outcome Value}
    (run : ArraySort δ policy r recv comparator h h' out)
    (short : ∀ h₁ st, Runs δ h (prepare r .inPlace recv comparator) h₁ (.ok st) → st.length ≤ 1) :
    (∃ e, Runs δ h (prepare r .inPlace recv comparator) h' (.error e) ∧ out = .error e) ∨
    ∃ st, Runs δ h (prepare r .inPlace recv comparator) h' (.ok st) ∧
      out = .ok (.object st.obj) := by
  cases run with
  | prepareError error => exact .inl ⟨_,error,rfl⟩
  | early beginSort => exact .inr ⟨_,beginSort,rfl⟩
  | sortError beginSort long =>
    have := short _ _ beginSort
    simp [Mode.returnsEarly,this] at long
  | write beginSort long =>
    have := short _ _ beginSort
    simp [Mode.returnsEarly,this] at long

theorem singleton_legal (r : Realm) :
    Allowed δ obj (compareObserved r .undefined) [.undefined] start true [] (.identity _) := by
  refine .stable (f := fun _ _ => .zero) ?_ ?_
  · constructor
    · constructor
      · constructor
        · intros; decide
        · intros; rfl
        · intros; rfl
        · intros; rfl
        · intros; assumption
        · intros; assumption
      · intro h reach x hx y hy after result exec
        obtain rfl := List.mem_singleton.mp hx
        obtain rfl := List.mem_singleton.mp hy
        change Runs _ _ (.done (Observation.mk .zero none)) _ _ at exec
        cases exec
        exact ⟨_,rfl,rfl⟩
      · intro h reach x hx y hy target chain after result change
        obtain rfl := List.mem_singleton.mp hx
        obtain rfl := List.mem_singleton.mp hy
        change Modified _ _ _ (.done (Observation.mk .zero none)) _ _ at change
        cases change
    · intro h reach x hx y hy
      obtain rfl := List.mem_singleton.mp hx
      obtain rfl := List.mem_singleton.mp hy
      exact ⟨h,⟨.zero,none⟩,.done⟩
  · constructor
    · intro _ _ negative
      exact False.elim ((by unfold neg; decide : ¬ neg .zero) negative)
    · exact fun _ _ lt _ => lt

def dense (r : Realm) : Cell :=
  {base := (arrayBase (some r.arrayProto) 1).put (key "0") ⟨.data .undefined true,true,true⟩,
   flavor := .array}

include source in
theorem toSorted_sparse (r : Realm) (out : ObjectId) (fresh : h.objects out = none) :
    let allocHeap := h.set out (Checks.ArrayMethods.target r 1)
    ArrayToSorted (objectDispatch r) askTwice r (.object obj) .undefined h
      (allocHeap.set out (dense r)) (.ok (.object out)) := by
  intro allocHeap
  have init : Runs (objectDispatch r) h (prepare r .copy (.object obj) .undefined)
      allocHeap (.ok ⟨obj,1,out⟩) := by
    simp only [prepare, ne_eq, not_true_eq_false, ↓reduceIte, lengthOfArrayLike, bind,
      toObject,Program.done,Program.bind,Runtime.get,invoke,Program.issue]
    refine .step (length_one r source) ?_
    simp only [Program.bind,one_length]
    refine .step (.alloc fresh) ?_
    exact .done
  have existsTarget : allocHeap.objects out = some (Checks.ArrayMethods.target r 1) := Heap.get_set _ _ _
  have arr : arrayLength (Checks.ArrayMethods.target r 1) 1 true := ⟨by decide,rfl⟩
  refine .write init rfl (.sorted (toSorted_reads (source_after_alloc r source fresh 1) r)
    (.finish rfl (singleton_legal r))) ?_
  change Runs _ _ (writeResult .copy ⟨obj,1,out⟩ [.undefined]) _ _
  refine .step (.format zero_string) ?_
  refine .step (.invoke existsTarget (h' := allocHeap.set out (dense r)) (result := .ok true)
    (body := arrayDefine r out (Checks.ArrayMethods.target r 1) (key "0") (dataDescriptor .undefined))
    rfl ?_) ?_
  · have zeroKey : Ordinary.arrayIndex (key "0") = some 0 := by
      change (if 0 < 4294967295 ∧ (([48] : Units) = digits decimal 0) then some 0 else none) = _
      have digits0 : digits decimal 0 = [48] := by rw [digits]; decide
      simp [digits0]
    simp only [arrayDefine,zeroKey,show key "0" ≠ lengthKey by decide,↓reduceIte]
    refine .step (.readArray existsTarget arr) ?_
    refine .step (.write existsTarget) ?_
    exact .done
  · exact .done

namespace Generator

variable {old new : Cell} {g : ObjectId} (ctx : ExecutionContext) (point : SuspensionPoint)

def stop : SuspensionPoint → Command Value
  | .awaitAt i => .suspendAt i
  | .yielding v => .yieldValue v

def restore (obj : ObjectId) (old new : Cell) (next : Program α) : Program α := do
  write obj new
  write obj old
  next

def restored (h : Heap) (obj : ObjectId) (old new : Cell) := (h.set obj new).set obj old

def onInput (input : Outcome Value) : Program (Unit ⊕ Completion) :=
  match input with
  | .ok v => .done (.inr (.normal (some v)))
  | .error e => .fail e

def iteration (obj : ObjectId) (old new : Cell) (point : SuspensionPoint) (_ : Unit) :=
  restore obj old new (.step (stop point) onInput)

def task (obj : ObjectId) (old new : Cell) (point : SuspensionPoint) :=
  Program.repeatFrom () (iteration obj old new point)

def continuation (obj : ObjectId) (old new : Cell) (point : SuspensionPoint)
    (input : Outcome Value) : Program Completion :=
  resumeLoop (onInput input) (iteration obj old new point) .endWith

theorem saved_only (task : Program Completion) (g : ObjectId) :
    ¬Modified δ obj h (.saveGenerator g ctx task (fun _ => .done ())) h' out := by
  intro change
  cases change with | afterSave _ tail => cases tail

theorem temporary_change (live : h.objects obj = some old) (different : old ≠ new) :
    h.objects obj ≠ (h.set obj new).objects obj := by
  rw [live,Heap.get_set]
  exact fun eq => different (Option.some.inj eq)

theorem loop_pause (live : h.objects obj = some old) (different : old ≠ new) :
    ModifiedSuspends δ obj h (task obj old new point) (restored h obj old new)
      point (continuation obj old new point) := by
  refine .duringLoop ?_
  refine .command (.changed (.write live) (temporary_change live different) .done)
    (.step (.write (Heap.get_set ..)) ?_)
  cases point
  · exact .here
  · exact .yielded

def paused (h : Heap) (g obj : ObjectId) (old new : Cell) (ctx : ExecutionContext)
    (point : SuspensionPoint) : Heap :=
  let editing := restored (h.beginGenerator g ctx) obj old new
  editing.pauseGenerator g h.contexts ⟨ctx,continuation obj old new point⟩ point

theorem driver_pause (live : h.objects obj = some old) (different : old ≠ new)
    (found : h.generators g = some ⟨ctx,fun _ => task obj old new point⟩) :
    Modified δ obj h (.issue (.driveGenerator g (.ok .undefined)))
      (paused h g obj old new ctx point) (.ok (.paused point)) := by
  exact .inGeneratorPause found (loop_pause point live different) rfl .done

/-- A generator can mutate a comparator's target and restore it before
yielding or awaiting. Looking only at the driver's final heap misses it. -/
theorem save_and_drive (live : h.objects obj = some old) (different : old ≠ new)
    (fresh : h.generators g = none) :
    let work := task obj old new point
    let saved := h.storeFrame g (some ⟨ctx,fun _ => work⟩)
    let final := paused saved g obj old new ctx point
    let p : Program GeneratorResult := .saveGenerator g ctx work
      (fun _ => .issue (.driveGenerator g (.ok .undefined)))
    Modified δ obj h p final (.ok (.paused point)) ∧
    Runs δ h p final (.ok (.paused point)) ∧ final.objects obj = h.objects obj := by
  intro work saved final p
  have found : saved.generators g = some ⟨ctx,fun _ => task obj old new point⟩ := by
    simp [saved,Heap.storeFrame,work]
  have change : Modified δ obj h p final (.ok (.paused point)) :=
    .afterSave fresh (driver_pause ctx point live different found)
  refine ⟨change, modified_runs change, ?_⟩
  cases point <;> simp [final,paused,Heap.pauseGenerator,Heap.storeFrame,restored,Heap.get_set,live]

/-- An outer async computation can itself reach an await after driving a
nested generator. Its continuation is separate from the generator's. -/
theorem outer_await (live : h.objects obj = some old) (different : old ≠ new)
    (fresh : h.generators g = none) (i : Nat) (k : Outcome Value → Program Completion) :
    let work := task obj old new point
    let saved := h.storeFrame g (some ⟨ctx,fun _ => work⟩)
    let final := paused saved g obj old new ctx point
    ModifiedSuspends δ obj h (.saveGenerator g ctx work fun _ =>
      .step (.driveGenerator g (.ok .undefined)) fun _ => .step (.suspendAt i) k)
      final (.awaitAt i) k := by
  intro work saved final
  have found : saved.generators g = some ⟨ctx,fun _ => task obj old new point⟩ := by
    simp [saved,Heap.storeFrame,work]
  exact .saved fresh (.command (driver_pause ctx point live different found) .here)

theorem nested_start (live : h.objects obj = some old) (different : old ≠ new)
    (fresh : h.generators g = none) (unused : h.suspensions i = none)
    (outer : ExecutionContext) (cap : PromiseCapability) (k : Outcome Value → Program Completion) :
    let work := task obj old new point
    let p : Program Unit := .startAsync outer cap (.saveGenerator g ctx work fun _ =>
      .step (.driveGenerator g (.ok .undefined)) fun _ => .step (.suspendAt i) k) .endWith
    ∃ final, Modified δ obj h p final (.ok ()) ∧ Runs δ h p final (.ok ()) ∧
      final.suspensions i = some ⟨outer,cap,k⟩ ∧
      final.generators g = some ⟨ctx,continuation obj old new point⟩ := by
  intro work p
  let running := {h with contexts := outer :: h.contexts}
  let saved := running.storeFrame g (some ⟨ctx,fun _ => work⟩)
  let pausedHeap := paused saved g obj old new ctx point
  let final := {pausedHeap with contexts := h.contexts, suspensions := (fun j =>
    if j = i then some ⟨outer,cap,k⟩ else pausedHeap.suspensions j)}
  have report : Modified δ obj h p final (.ok ()) := by
    refine .inAsync (h' := final) ?_ .done
    have top : pausedHeap.contexts = outer :: h.contexts := by cases point <;> rfl
    have unused' : pausedHeap.suspensions i = none := by cases point <;> exact unused
    exact .suspend (outer_await (h := running) ctx point live different fresh i k) top unused'
  refine ⟨final,report,modified_runs report,by simp [final],?_⟩
  cases point <;> simp [final,pausedHeap,paused,Heap.pauseGenerator,Heap.storeFrame]

theorem driver_finish (live : h.objects obj = some old) (different : old ≠ new)
    (found : h.generators g = some ⟨ctx,fun _ =>
      restore obj old new (.done (.normal none))⟩) :
    let final := restored (h.beginGenerator g ctx) obj old new
    Modified δ obj h (.issue (.driveGenerator g (.ok .undefined)))
      {final with contexts := h.contexts} (.ok (.finish (.normal none))) := by
  intro final
  refine .inGeneratorFinish (h' := final) (result := .normal none) found ?_ .done
  exact .changed (.write live) (temporary_change live different) (.step (.write (Heap.get_set ..)) .done)

end Generator
end Checks.Sort
