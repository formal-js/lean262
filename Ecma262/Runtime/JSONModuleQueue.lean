module

public import Ecma262.Runtime.JSONModuleQueueStores
public import Ecma262.Runtime.JSONModuleAuditParse
public import Ecma262.Runtime.SourceRejection.Errors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONModuleQueue
open Grammar JSON

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {h f : Heap} {r caller : Realm} {source : JSString}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {m : ModuleId}
  {errors : SyntaxErrors} {node : Node} {t : Tree}

/-- All finite literal evaluations preserve the enclosing containers, both
queues and the graph-loading state. This induction covers arbitrary trees,
including duplicate property names and all permitted index renderings. -/
theorem tree (defs : Definitions δ) (r : Realm) (t : Tree) : Quiet δ (evaluateTree r t) := by
  let leaf := fun (_ : Tree) (_ : JSString) (v : Value) => Program.done v
  let arr := fun (_ : Tree) => evalArray r
  let obj := fun (_ : Tree) => evalObject r
  induction t using Tree.fold.induct
      (motive_2 := fun ps => ∀ field ∈ Tree.foldObject leaf arr obj ps, Quiet δ field.2)
      (motive_3 := fun ts => ∀ p ∈ Tree.foldArray leaf arr obj ts, Quiet δ p) with
  | case1 src v =>
    rw [evaluateTree,Tree.fold]
    intro h f out run
    cases run
    exact ⟨.same,⟨v,rfl⟩,fun _ => .done⟩
  | case2 ts ih =>
    rw [evaluateTree,Tree.fold]
    intro _ _ _ run
    exact array (r := r) defs _ ih run
  | case3 ps ih =>
    rw [evaluateTree,Tree.fold]
    intro _ _ _ run
    exact object (r := r) defs _ ih run
  | case4 | case6 =>
    rename_i p mem
    simp only [Tree.foldArray,Tree.foldObject,List.not_mem_nil] at mem
  | case5 t ts one more | case7 _ t ts one more =>
    rename_i p mem
    simp only [Tree.foldArray,Tree.foldObject,List.mem_cons] at mem
    rcases mem with rfl | later
    · intro _ _ _ run; exact one run
    · intro _ _ _ run; exact more _ later run

theorem evaluate (defs : Definitions δ) (d : Script.Derived r source node t)
    (run : Runs δ h (Script.evaluate r node) f out) :
    Extends h f ∧ (∃ v, out = .ok ⟨node,v⟩) ∧ Replay δ h (Script.evaluate r node) f out := by
  rw [Script.evaluated d.projects] at run
  obtain ⟨_,_,literal,stop⟩ := Conventions.steps_iff.mp run
  obtain ⟨frame,⟨v,rfl⟩,again⟩ := tree defs r t literal
  cases stop
  refine ⟨frame,⟨v,rfl⟩,fun donor => ?_⟩
  rw [Script.evaluated d.projects]
  exact Runs.bind_normal (again donor) .done

/-- Under the actual definitions, abrupt JSON-module parsing is exactly a
syntax fault on invalid input. The runtime has not yet allocated the
diagnostic. No assumption is made about availability of fresh cells. -/
theorem abrupt_iff (defs : Definitions δ) :
    Runs δ h (parseJSONModule r source) f (.error e) ↔
      ¬JSONText.Text (UTF16.stringToCodePoints source) ∧ f = h ∧ e = .fault .syntaxError := by
  rw [JSONModuleAudit.abrupt_iff]
  apply or_iff_left
  rintro ⟨_,_,d,run⟩
  obtain ⟨_,⟨_,bad⟩,_⟩ := evaluate defs d run
  contradiction

theorem rejected_iff (defs : Definitions δ) :
    Runs δ h (reportSyntaxErrors r (parseJSONModule r source)) f (.ok (.error errors)) ↔
      ¬JSONText.Text (UTF16.stringToCodePoints source) ∧ h.objects errors.first = none ∧
        f = SourceRejection.diagnosed r h errors.first ∧ errors.more = [] := by
  constructor
  · intro run
    obtain ⟨_,parse,free,rfl,none⟩ := SourceRejection.reportedError run
    obtain ⟨bad,rfl,_⟩ := (abrupt_iff defs).mp parse
    exact ⟨bad,free,rfl,none⟩
  · obtain ⟨err,more⟩ := errors
    rintro ⟨bad,free,rfl,eq⟩
    change more = [] at eq
    subst more
    exact SourceRejection.report ((abrupt_iff defs).mpr ⟨bad,rfl,rfl⟩) free

theorem accepted_iff (defs : Definitions δ) :
    Runs δ h (reportSyntaxErrors r (parseJSONModule r source)) f (.ok (.ok m)) ↔
      ∃ node t before v, Script.Derived r source node t ∧
        Runs δ h (Script.evaluate r node) before (.ok ⟨node,v⟩) ∧ Extends h before ∧
        h.modules m = none ∧ f = before.setModule m (JSONModuleAudit.record r v (some source)) := by
  constructor
  · intro run
    obtain ⟨node,t,before,v,d,exec,free,eq⟩ :=
      JSONModuleAudit.normal_iff.mp (SourceSuccess.reported run)
    have frame := (evaluate defs d exec).1
    rw [frame.modules] at free
    exact ⟨node,t,before,v,d,exec,frame,free,eq⟩
  · rintro ⟨_,_,_,_,d,exec,frame,free,eq⟩
    rw [←frame.modules] at free
    have parse := JSONModuleAudit.normal_iff.mpr ⟨_,_,_,_,d,exec,free,eq⟩
    exact Runs.bind_normal parse.capture .done

theorem queues (defs : Definitions δ)
    (run : Runs δ h (reportSyntaxErrors r (parseJSONModule r source)) f (.ok result)) :
    f.loadRequests = h.loadRequests ∧ f.dynamicRequests = h.dynamicRequests := by
  cases result with
  | ok id =>
    obtain ⟨_,_,_,_,_,_,frame,_,rfl⟩ := (accepted_iff defs).mp run
    exact ⟨frame.graph,frame.dynamic⟩
  | error es =>
    obtain ⟨_,_,rfl,_⟩ := (rejected_iff defs).mp run
    exact ⟨rfl,rfl⟩

theorem preserved (run : Runs (ecmaDispatch caller opts host policy) h
    (reportSyntaxErrors r (parseJSONModule r source)) f (.ok result)) :
    f.loadRequests = h.loadRequests ∧ f.dynamicRequests = h.dynamicRequests :=
  queues (standard caller opts host policy) run

/-- Genuine syntax failures need no constraints on the dispatch table.
There are no literal evaluation steps preceding the fresh diagnostic. -/
theorem malformed (bad : ¬JSONText.Text (UTF16.stringToCodePoints source))
    (run : Runs δ h (reportSyntaxErrors r (parseJSONModule r source)) f (.ok result)) :
    f.loadRequests = h.loadRequests ∧ f.dynamicRequests = h.dynamicRequests := by
  cases result with
  | ok id =>
    have parse := SourceSuccess.reported run
    rw [JSONModuleAudit.invalid bad] at parse
    cases parse
  | error es =>
    obtain ⟨_,parse,_,rfl,_⟩ := SourceRejection.reportedError run
    rw [JSONModuleAudit.invalid bad] at parse
    cases parse
    exact ⟨rfl,rfl⟩

private def enqueue (g : LoadRequest) (d : DynamicLoadRequest) (answer : Outcome Bool) :
    Program Bool := do
  Program.issue (.requestModule g)
  Program.issue (.requestDynamic d)
  Program.endWith answer

private def altered (g : LoadRequest) (d : DynamicLoadRequest) (answer : Outcome Bool) :
    Dispatch where
  body := fun _ _ _ method =>
    match method with
    | .defineOwn .. => some (enqueue g d answer)
    | _ => none

/-- Arbitrary Dispatch records need not implement ordinary property
definition. An explicit counterexample changes both queues while reading
the same valid source, on both a normal and a diagnostic path. These are
not executions of ecmaDispatch. -/
theorem unrestricted (r : Realm) (g : LoadRequest) (d : DynamicLoadRequest) :
    ∃ (start : Heap) (good bad : Dispatch) (success failure : Heap),
      start.loadRequests = [] ∧ start.dynamicRequests = [] ∧
      Runs good start (reportSyntaxErrors r (parseJSONModule r (lit "{\"x\":null}"))) success
        (.ok (.ok ⟨0⟩)) ∧ success.loadRequests = [g] ∧ success.dynamicRequests = [d] ∧
      Runs bad start (reportSyntaxErrors r (parseJSONModule r (lit "{\"x\":null}"))) failure
        (.ok (.error {first := ⟨1⟩})) ∧ failure.loadRequests = [g] ∧ failure.dynamicRequests = [d] := by
  let start : Heap := {objects := fun _ => none,envs := fun _ => none}
  let source := lit "{\"x\":null}"
  let cell : Cell := {base := Ordinary.create (some r.objectProto)}
  let allocated := start.set ⟨0⟩ cell
  let queued := (allocated.enqueueGraph g).enqueueDynamic d
  let success := queued.setModule ⟨0⟩ (JSONModuleAudit.record r (.object ⟨0⟩) (some source))
  let failure := SourceRejection.diagnosed r queued ⟨1⟩
  have here : allocated.objects ⟨0⟩ = some cell := Heap.get_set ..
  have effect (answer : Outcome Bool) : Runs (altered g d answer) allocated
      (enqueue g d answer) queued answer := .step .requestModule (.step .requestDynamic .done)
  have parse : Runs (altered g d (.ok true)) start
      (parseJSONModule r source) success (.ok ⟨0⟩) := by
    refine .step (.alloc rfl) (.step (.invoke here rfl (effect (.ok true))) ?_)
    exact (JSONModuleAudit.save_iff (h := queued) (s := source) (r := r) (v := .object ⟨0⟩)).mpr
      ⟨⟨0⟩,rfl,rfl,rfl⟩
  have reject : Runs (altered g d (.error (.fault .syntaxError))) start
      (parseJSONModule r source) queued (.error (.fault .syntaxError)) :=
    .step (.alloc rfl) (.step (.invoke here rfl (effect (.error (.fault .syntaxError)))) .done)
  exact ⟨start,_,_,success,failure,rfl,rfl,Runs.bind_normal parse.capture .done,rfl,rfl,
    Runs.bind_normal reject.capture (.step (.alloc (show queued.objects ⟨1⟩ = none from rfl)) .done),rfl,rfl⟩

end Ecma262.Runtime.JSONModuleQueue
