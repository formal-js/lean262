import Ecma262.Runtime.FunctionExecution
import Checks.Sort

namespace Checks.SortDispatch

open Ecma262 Ecma262.Runtime Ecma262.Runtime.Sort Ecma262.Runtime.SortDispatch
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {h h' : Heap} {policy : Policy} {obj fn buf : ObjectId}
  (r caller : Realm) {cell : Cell} {typed copy : Bool}

theorem symbol_abrupt (s : SymbolId) (installed : δ.sortPolicy = some Checks.Sort.askTwice) :
    Runs δ h (Program.repeatFrom []
      (advance obj (compareObserved r .undefined) [.symbol s,.null])) h
      (.error (.fault .typeError)) :=
  .loop (ofSchedule installed (Checks.Sort.symbol_stops_immediately r s)) .done

/-- A seemingly valid permutation can invert two distinct but tied values.
This implementation is rejected at its initial decision. -/
def reversed : Policy where
  next _ items _ _ :=
    if h : items.length = Checks.Sort.ties.length then .finish (h.symm ▸ Checks.Sort.swap)
    else .finish (.identity _)

theorem unstable_rejected :
    ¬LegalAt δ reversed obj (compareObserved r .undefined) Checks.Sort.ties h true := by
  intro legal
  exact Checks.Sort.cannot_swap_ties r (legal h [] Checks.Sort.swap .initial rfl)

theorem ties_legal :
    LegalAt δ Checks.Sort.askTwice obj (compareObserved r .undefined) Checks.Sort.ties h true := by
  intro current history π _ decision
  simp only [Checks.Sort.askTwice] at decision
  split at decision
  · split at decision
    · contradiction
    · cases decision
      refine .stable (Checks.Sort.tie_consistent r) ?_
      exact ⟨fun _ _ bad => False.elim ((by unfold neg; decide : ¬neg .zero) bad),
        fun _ _ before _ => before⟩
  · contradiction

theorem stable_execution (installed : δ.sortPolicy = some Checks.Sort.askTwice) :
    let cmp := compareObserved r .undefined
    let values := Checks.Sort.ties
    Repeats δ h [] (advance obj cmp values) h (.ok values) ∧
    Schedule δ Checks.Sort.askTwice obj cmp values h true h [] h (.ok values) := by
  intro cmp values
  have steps : Repeats δ h [] (advance obj cmp values) h (.ok values) := by
    refine ofSchedule (start := h) (defaultArray := true) installed ?_
    refine .next (i := ⟨0,by decide⟩) (j := ⟨1,by decide⟩) (obs := Checks.Sort.tieObservation)
      rfl .done ?_
    refine .next (i := ⟨0,by decide⟩) (j := ⟨1,by decide⟩) (obs := Checks.Sort.tieObservation)
      rfl .done ?_
    refine .finish (π := .identity _) rfl ?_
    refine .stable (Checks.Sort.tie_consistent r) ?_
    exact ⟨fun _ _ bad => False.elim ((by unfold neg; decide : ¬neg .zero) bad),
      fun _ _ before _ => before⟩
  exact ⟨steps,toSchedule installed (ties_legal r) .initial steps⟩

theorem non_callable (recv : Value) :
    sortBuiltin r typed copy recv .null = .raise .typeError := by
  cases typed <;> cases copy <;> rfl

def emptyView (buf : ObjectId) : Cell :=
  {base := Ordinary.create none, typedArray := some (fixedTypedArray buf .i32 0 0)}

def emptyBuffer : Cell :=
  {base := Ordinary.create none, buffer := some {data := some (.localBytes [])}}

theorem empty_typed (installed : δ.sortPolicy = some Checks.Sort.askTwice)
    (view : h.objects obj = some (emptyView buf)) (buffer : h.objects buf = some emptyBuffer) :
    Runs δ h (sortBuiltin r true false (.object obj) .undefined) h (.ok (.object obj)) := by
  refine Request.ofEvaluation (q := ⟨r,true,.inPlace,.object obj,.undefined⟩) installed ?_
  change TypedFn.sort _ _ _ _ _ _ _ _
  have noReads : Runs δ h (collect obj 0 .readThrough) h (.ok []) := by
    simp only [collect, Std.Legacy.Range.forIn_eq_forIn_range']
    exact .done
  refine .write (state := ⟨obj,0,obj⟩) (h₁ := h) (h₂ := h) (items := []) ?_
    (.sorted (items := []) noReads (.finish rfl Checks.Sort.empty_legal)) .done
  exact .step (.read view) (.step (.read buffer) (.step .resolve
    (.step (.read buffer) (.step .resolve .done))))

/-- An ordinary [[Call]] through ecmaDispatch uses the callee's realm,
restores the caller stack and reaches the same checked sorting body. -/
theorem typed_call (found : h.objects fn = some cell)
    (tag : cell.flavor = .builtin (.sort true false)) (realm : cell.realm = some r)
    (view : h.objects obj = some (emptyView buf)) (buffer : h.objects buf = some emptyBuffer) :
    Runs (ecmaDispatch caller {} {} (some Checks.Sort.askTwice)) h
      (invoke fn (.call (.object obj) [])) h (.ok (.object obj)) := by
  let ctx : ExecutionContext := {realm := r, function := some fn}
  let start := {h with contexts := ctx :: h.contexts}
  refine .step (.invoke found (body := withContext ctx
    (exposeThrow r (sortBuiltin r true false (.object obj) .undefined))) ?_
    (withContext_restores _ h start ctx _ _ ?_)) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,realm,builtinCall,ctx,argument]
  · exact Runs.expose_normal _ (empty_typed r rfl view buffer)

theorem ecma_call (found : h.objects fn = some cell)
    (tag : cell.flavor = .builtin (.sort typed copy)) (realm : cell.realm = some r)
    (recv : Value) (args : List Value) (v : Value) (host : Host) (opts : ScriptSyntax.Options)
    (run : Request.evaluation ⟨r,typed,if copy then .copy else .inPlace,recv,argument args 0⟩
      (ecmaDispatch caller opts host (some policy)) policy
      {h with contexts := {realm := r, function := some fn} :: h.contexts} h' (.ok v)) :
    Runs (ecmaDispatch caller opts host (some policy)) h (invoke fn (.call recv args))
      {h' with contexts := h.contexts} (.ok v) := by
  let ctx : ExecutionContext := {realm := r, function := some fn}
  refine .step (.invoke found (body := withContext ctx
    (exposeThrow r (sortBuiltin r typed copy recv (argument args 0)))) ?_
    (withContext_restores _ h h' ctx _ _ ?_)) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,realm,builtinCall,ctx]
  · exact Runs.expose_normal r (Request.ofEvaluation rfl run)

def emptyArray (r : Realm) : Cell := {base := arrayBase (some r.arrayProto) 0, flavor := .array}

theorem copy_call (found : h.objects fn = some cell)
    (tag : cell.flavor = .builtin (.sort false true)) (realm : cell.realm = some r)
    (array : h.objects obj = some (emptyArray r)) (fresh : h.objects out = none) :
    Runs (ecmaDispatch caller {} {} (some Checks.Sort.askTwice)) h (invoke fn (.call (.object obj) []))
      (h.set out (emptyArray r)) (.ok (.object out)) := by
  let start := {h with contexts := {realm := r, function := some fn} :: h.contexts}
  let finish := start.set out (emptyArray r)
  let impl := ecmaDispatch caller {} {} (some Checks.Sort.askTwice)
  refine ecma_call (h' := finish) r caller found tag realm (.object obj) [] (.object out) {} {} ?_
  change ArrayToSorted impl Checks.Sort.askTwice r (.object obj) .undefined start finish _
  have length : Executes impl start (.invoke obj (.get lengthKey (.object obj))) start
      (.ok (.number .zero)) := by
    refine .invoke array (body := ordinaryGet obj lengthKey (.object obj)) rfl ?_
    exact .step (.invoke array (body := .done ((emptyArray r).base.own lengthKey)) rfl .done) .done
  have noReads : Runs impl finish (collect obj 0 .readThrough) finish (.ok []) := by
    simp only [collect, Std.Legacy.Range.forIn_eq_forIn_range']
    exact .done
  refine .write (state := ⟨obj,0,out⟩) (h₁ := finish) (h₂ := finish) (items := []) ?_ rfl
    (.sorted (items := []) noReads (.finish rfl Checks.Sort.empty_legal)) .done
  have zero : interpret (toLength r.options (.number Number.zero)) = Program.done Number.zero := by
    change Program.done (Number.ofInt ((Extended.finite Number.zero.intForBits).clamp (2^53 - 1))) = _
    rw [show Number.ofInt ((Extended.finite Number.zero.intForBits).clamp (2^53 - 1)) =
      Number.zero by decide]
  simp only [prepare,ne_eq,not_true_eq_false,↓reduceIte,lengthOfArrayLike,bind,
    toObject,Program.done,Program.bind,Runtime.get,invoke,Program.issue]
  refine .step length ?_
  simp only [Program.bind,zero]
  refine .step (.alloc fresh) ?_
  exact .done

end Checks.SortDispatch
