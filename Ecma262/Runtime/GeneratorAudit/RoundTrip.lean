module

public import Ecma262.Runtime.GeneratorAudit.Closure
public import Ecma262.Runtime.GeneratorAudit.Yield

@[expose] public section

namespace Ecma262.Runtime.GeneratorAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {op : GeneratorMethod} {v recv : Value}
    {h f : Heap} {g : ObjectId} {c : Cell} {s : GeneratorSlots}
    {brand : Option JSString} {input out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

open GeneratorFunctions (Family Suspended Entry methodName)
open Enumeration (publish hasDone)
open PromiseAudit (Code entered)
open StandardObjects (own Attributes)
open ArrayFromAsync (task pause_task)
variable {owner : Realm} {fn id proto : ObjectId}

def link (r : Realm) (h : Heap) (op : GeneratorMethod) (fn : ObjectId) : Prop :=
  own h (r.generatorProto false) (.str (methodName op)) =
    some (Attributes.data {} (.object fn)) ∧ Code r h fn (.generatorMethod false op)

theorem lookup (layout : Family r h false) (op : GeneratorMethod) : ∃ fn, link r h op fn := by
  obtain ⟨fn,property,⟨_,found,realm,kind,yes,_⟩,_⟩ := layout.methods op
  exact ⟨fn,property,⟨_,found,kind,realm,yes⟩⟩

/-- A synchronous generator with body `return yield v`. The common
`task` helper wraps the return in the actual completion handler. -/
def echo (owner : Realm) (v : Value) : Statement := task owner (yieldOp owner v)

def rest (owner : Realm) (o : Outcome Value) : Statement := task owner (.endWith o)

def parked (h : Heap) (g : ObjectId) (proto : ObjectId) (owner : Realm) : Prop :=
  h.objects g = some (changed (GeneratorFunctions.initial false proto) {asynchronous := false}
    .suspendedYield) ∧ ∃ ctx, h.generators g = some ⟨ctx,rest owner⟩

/-- Public next enters the saved generator context and returns the
body-realm result. Other objects (in particular any borrowed method to
be invoked next) retain their pre-call cells. -/
theorem start (ready : Suspended h g false proto (echo owner v))
    (code : Code r h fn (.generatorMethod false .next)) (fresh : h.objects id = none)
    (args : List Value) :
    ∃ mid, Runs dispatch h (call (.object fn) (.object g) args) mid (.ok (.object id)) ∧
      parked mid g proto owner ∧ mid.contexts = h.contexts ∧
      mid.objects id = some (hasDone owner v false) ∧
      ∀ i, i ≠ g → i ≠ id → mid.objects i = h.objects i := by
  let start := PromiseAudit.entered r fn h
  let base := GeneratorFunctions.initial false proto
  let slots : GeneratorSlots := {asynchronous := false}
  have ready' : Suspended start g false proto (echo owner v) := ⟨ready.instanceCell,ready.saved⟩
  obtain ⟨ctx,_,step⟩ := first (initial := initial) (opts := opts) (host := host)
    (policy := policy) (r := r) ready' (argument args 0)
  let current := {ctx with generator := some g}
  let active := marked start g base slots
  let begin := active.beginGenerator g current
  let stopped := publish owner begin id v false
  let yielded := afterYield stopped start.contexts g current (rest owner)
    (.object id) (changed base slots .executing) {slots with state := .executing}
  have diff : g ≠ id := by rintro rfl; rw [ready.instanceCell] at fresh; contradiction
  have free : begin.objects id = none :=
    (Heap.get_other _ _ _ _ diff.symm).trans fresh
  have mode : begin.generatorKind = some false :=
    (reentry (δ := dispatch) (s := slots) current rfl rfl start base rfl).2.1
  have pause : Suspends dispatch begin (echo owner v) stopped (.yielding (.object id)) (rest owner) :=
    pause_task ((yield_iff (fun _ _ _ _ _ => rfl) mode).mpr ⟨id,free,rfl,rfl,rfl⟩)
  have seen : stopped.objects g = some (changed base slots .executing) := by
    simp only [stopped,publish,Heap.get_other _ _ _ _ diff]
    exact Heap.get_set ..
  have ran : Runs dispatch start (generatorMethod r .next (.object g) (argument args 0)) yielded
      (.ok (.object id)) := (step ..).mpr
    ⟨stopped,_,_,seen,rfl,.inr ⟨current,_,_,pause,rfl,rfl,rfl⟩⟩
  let back := {yielded with contexts := h.contexts}
  refine ⟨back,?_,⟨Heap.get_set ..,current,?_⟩,rfl,?_,?_⟩
  · rw [code.call_iff]
    exact withContext_restores _ _ _ _ _ _ (ran.expose_normal r)
  · change (stopped.storeFrame g (some ⟨current,rest owner⟩)).generators g = _
    simp [Heap.storeFrame]
  · change (stopped.set g _).objects id = _
    rw [Heap.get_other _ _ _ _ diff.symm]
    exact Heap.get_set ..
  · intro i ig other
    change (stopped.set g _).objects i = _
    simp only [stopped,publish,Heap.get_other _ _ _ _ ig,Heap.get_other _ _ _ _ other]
    exact Heap.get_other _ _ _ _ ig

def answer (op : GeneratorMethod) (v : Value) : Completion :=
  if op = .throwValue then .throw v else .returnValue v

theorem receives (op : GeneratorMethod) (v : Value) :
    rest owner (op.input v) = .done (answer op v) := by
  cases op <;> rfl

def terminalResult (r : Realm) (op : GeneratorMethod) (v : Value) (id : ObjectId)
    (f : Heap) (out : Outcome Value) : Prop :=
  if op = .throwValue then f.objects id = none ∧ out = .error (.thrown v)
  else f.objects id = some (hasDone r v true) ∧ out = .ok (.object id)

def exhausted (f : Heap) (g : ObjectId) (proto : ObjectId) : Prop :=
  f.objects g = some (changed (GeneratorFunctions.initial false proto) {asynchronous := false}
    .completed) ∧ f.generators g = none

theorem stop (ready : parked h g proto owner)
    (code : Code r h fn (.generatorMethod false op)) (fresh : h.objects id = none)
    (v : Value) :
    ∃ f out, Runs dispatch h (call (.object fn) (.object g) [v]) f out ∧
      exhausted f g proto ∧ f.contexts = h.contexts ∧ terminalResult r op v id f out ∧
      ∀ i, i ≠ g → i ≠ id → f.objects i = h.objects i := by
  obtain ⟨live,ctx,saved⟩ := ready
  let start := PromiseAudit.entered r fn h
  let base := GeneratorFunctions.initial false proto
  let slots : GeneratorSlots := {asynchronous := false}
  let cell := changed base slots .suspendedYield
  let active := marked start g cell {slots with state := .suspendedYield}
  let mid := active.beginGenerator g ctx
  let terminal := afterFinish mid start.contexts g (changed base slots .executing)
    {slots with state := .executing}
  have diff : g ≠ id := by rintro rfl; rw [live] at fresh; contradiction
  have keep : ∀ i, i ≠ g → terminal.objects i = h.objects i := by
    intro i ig
    exact (Heap.get_other _ _ _ _ ig).trans (show active.objects i = _ from Heap.get_other _ _ _ _ ig)
  have free : terminal.objects id = none := (keep id diff.symm).trans fresh
  have seen : mid.objects g = some (changed base slots .executing) := Heap.get_set ..
  have finishRun : ∀ f out, finish r (answer op v) terminal f out →
      Runs dispatch start (generatorMethod r op (.object g) v) f out := by
    intro f out deliver
    rw [again (h := start) live rfl rfl rfl rfl saved]
    change BodyStep dispatch r g start.contexts (rest owner (op.input v)) mid f out
    rw [receives]
    exact ⟨mid,_,_,seen,rfl,.inl ⟨_,.done,deliver⟩⟩
  by_cases throw : op = .throwValue
  · subst op
    have ran := finishRun terminal (.error (.thrown v)) ⟨rfl,rfl⟩
    refine ⟨{terminal with contexts := h.contexts},_,?_,⟨Heap.get_set ..,?_⟩,
      rfl,⟨free,rfl⟩,fun i ne _ => keep i ne⟩
    · rw [code.call_iff]
      exact withContext_restores _ _ _ _ _ _ (ran.expose_thrown r)
    · change (active.storeFrame g none).generators g = none
      simp [Heap.storeFrame]
  · let last := publish r terminal id v true
    have shown : finish r (answer op v) terminal last (.ok (.object id)) := by
      rw [answer,ite_eq_right throw]
      exact ⟨id,free,rfl,rfl⟩
    have ran := finishRun _ _ shown
    refine ⟨{last with contexts := h.contexts},.ok (.object id),?_,⟨?_,?_⟩,rfl,?_,?_⟩
    · rw [code.call_iff]
      cases op <;> exact withContext_restores _ _ _ _ _ _ (ran.expose_normal r)
    · change last.objects g = _
      simp only [last,publish,Heap.get_other _ _ _ _ diff]
      exact Heap.get_set ..
    · change (active.storeFrame g none).generators g = none
      simp [Heap.storeFrame]
    · rw [terminalResult,ite_eq_right throw]
      exact ⟨Heap.get_set ..,rfl⟩
    · intro i ig other
      change last.objects i = _
      simp only [last,publish,Heap.get_other _ _ _ _ other,keep _ ig]

end Ecma262.Runtime.GeneratorAudit
