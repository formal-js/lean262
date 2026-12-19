module

public import Ecma262.Runtime.ImportSchedule

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportSchedule

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- The unique outcome of every execution of the given program from this
heap. Existence is included so an unexecutable branch cannot certify a
dispatch. Neither fresh allocation nor arbitrary host calls are assumed
deterministic. -/
structure Determined (δ : Dispatch) (h : Heap) (p : Program α) (f : Heap) (x : Outcome α) : Prop where
  run : Runs δ h p f x
  unique : ∀ {g y}, Runs δ h p g y → g = f ∧ y = x

namespace Determined

variable {δ : Dispatch} {h f g mid : Heap} {op : Command α} {v : Outcome α}

/-- Read back the relevant primitive observations. The outer none means
the command is out of scope. The inner none means a required lookup had
no result. Only an actual Executes derivation licenses a transition. -/
private def observe (δ : Dispatch) (h : Heap) : {α : Type} → Command α → Option (Heap × Option α)
  | _, .read o => some (h,h.objects o)
  | _, .write o c => some (h.set o c,some ())
  | _, .readRecord i => some (h,h.promiseRecords i)
  | _, .writeRecord i p =>
      some ({h with promiseRecords := fun j => if j = i then some p else h.promiseRecords j},some ())
  | _, .readModule m => some (h,h.modules m)
  | _, .writeModule m x => some (h.setModule m x,some ())
  | _, .readLoadingState i => some (h,h.loadingStates i)
  | _, .writeLoadingState i s => some (h.setLoadingState i s,some ())
  | _, .takeRequest i => some ({h with loadRequests := h.loadRequests.eraseIdx i},h.loadRequests[i]?)
  | _, .takeDynamicRequest i =>
      some ({h with dynamicRequests := h.dynamicRequests.eraseIdx i},h.dynamicRequests[i]?)
  | _, .requestModule req => some ((h.enqueueGraph req),some ())
  | _, .requestDynamic req => some ((h.enqueueDynamic req),some ())
  | _, .readImportHistory ref => some (h,some (h.importHistory ref))
  | _, .writeImportHistory ref data =>
      some ({h with importHistory := fun j => if j = ref then data else h.importHistory j},some ())
  | _, .resolve x => some (h,x)
  | _, .contexts => some (h,some h.contexts)
  | _, .replaceContexts stack => some ({h with contexts := stack},some ())
  | _, .trackRejection obj handled =>
      some ({h with rejectionEvents := h.rejectionEvents ++ [(obj,handled)]},some ())
  | _, .supportedAttributes => some (h,some (Grammar.hostGetSupportedImportAttributes δ.host.importAttributes))
  | _, _ => none

private theorem observed (work : Executes δ h op f v) :
    observe δ h op = none ∨ ∃ x, observe δ h op = some (f,some x) ∧ v = .ok x := by
  cases work <;> try first | exact .inl rfl | exact .inr ⟨_,rfl,rfl⟩
  all_goals exact .inr ⟨_,by simp only [observe, *],rfl⟩

/-- Invocation is inverted down to the body chosen by the dispatcher.
HostLoadImportedModule likewise requires a run of the actual hook. -/
private def nested (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .invoke o m, out =>
      ∃ c p, h.objects o = some c ∧ δ.body h.contexts o c m = some p ∧ Runs δ h p f out
  | _, .hostLoadImportedModule src req data, out =>
      ∃ result, Runs δ h (δ.host.loadImportedModule src req data) f (.ok result) ∧ out = .ok result
  | _, _, _ => True

private theorem descend (work : Executes δ h op f v) : nested δ h f op v := by
  cases work <;> try exact True.intro
  case invoke a b run => exact ⟨_,_,a,b,run⟩
  case hostLoadImportedModule run => exact ⟨_,run,rfl⟩

structure Action (δ : Dispatch) (h : Heap) (cmd : Command α) (f : Heap) (x : Outcome α) : Prop where
  run : Executes δ h cmd f x
  unique : ∀ {g y}, Executes δ h cmd g y → g = f ∧ y = x

theorem Action.plain (cmd : Executes δ h op f v) (visible : (observe δ h op).isSome = true) :
    Action δ h op f v := by
  have some : observe δ h op ≠ none := by intro e; rw [e] at visible; contradiction
  refine ⟨cmd,?_⟩
  intro g y other
  obtain ⟨_,seen,rfl⟩ := (observed cmd).resolve_left some
  obtain ⟨_,same,rfl⟩ := (observed other).resolve_left some
  cases Option.some.inj (seen.symm.trans same)
  exact ⟨rfl,rfl⟩

theorem Action.invoke {m : Method α} {obj : ObjectId} {c : Cell} {body : Program α}
    (live : h.objects obj = some c) (method : δ.body h.contexts obj c m = some body)
    (inner : Determined δ h body f v) : Action δ h (.invoke obj m) f v := by
  refine ⟨.invoke live method inner.run,?_⟩
  intro _ _ other
  obtain ⟨_,_,read,route,work⟩ := descend other
  cases Option.some.inj (live.symm.trans read)
  cases Option.some.inj (method.symm.trans route)
  exact inner.unique work

theorem Action.host {src req data answer}
    (inner : Determined δ h (δ.host.loadImportedModule src req data) f (.ok answer)) :
    Action δ h (.hostLoadImportedModule src req data) f (.ok answer) := by
  refine ⟨.hostLoadImportedModule inner.run,?_⟩
  intro _ _ other
  obtain ⟨_,work,rfl⟩ := descend other
  exact inner.unique work

variable {k : Outcome α → Program β} {result : Outcome β}

theorem done : Determined δ h (.endWith v) h v := by
  refine ⟨.done,?_⟩
  intro _ _ other; cases other; exact ⟨rfl,rfl⟩

theorem nestedStep (act : Action δ h op mid v) (tail : Determined δ mid (k v) f result) :
    Determined δ h (.step op k) f result := by
  refine ⟨.step act.run tail.run,?_⟩
  intro _ _ other
  cases other with
  | step cmd next =>
    obtain ⟨rfl,rfl⟩ := act.unique cmd
    exact tail.unique next

theorem step (cmd : Executes δ h op mid v) (tail : Determined δ mid (k v) f result)
    (visible : (observe δ h op).isSome = true := by rfl) :
    Determined δ h (.step op k) f result :=
  nestedStep (Action.plain cmd visible) tail

structure Iterations (δ : Dispatch) (h : Heap) (s : σ) (body : σ → Program (σ ⊕ α))
    (f : Heap) (x : Outcome α) : Prop where
  run : Repeats δ h s body f x
  unique : ∀ {g y}, Repeats δ h s body g y → g = f ∧ y = x

variable {s next : σ} {body : σ → Program (σ ⊕ α)}

theorem Iterations.stop {x : α} (act : Determined δ h (body s) f (.ok (.inr x))) :
    Iterations δ h s body f (.ok x) := by
  refine ⟨.stop act.run,?_⟩
  intro _ _ other
  cases other with
  | stop work =>
    obtain ⟨rfl,eq⟩ := act.unique work
    cases eq; exact ⟨rfl,rfl⟩
  | abrupt work | more work _ => cases (act.unique work).2

theorem Iterations.more (act : Determined δ h (body s) mid (.ok (.inl next)))
    (tail : Iterations δ mid next body f v) : Iterations δ h s body f v := by
  refine ⟨.more act.run tail.run,?_⟩
  intro _ _ other
  cases other with
  | stop work | abrupt work => cases (act.unique work).2
  | more work rest =>
    obtain ⟨rfl,eq⟩ := act.unique work
    cases eq; exact tail.unique rest

theorem loop (iter : Iterations δ h s body mid v) (tail : Determined δ mid (k v) f result) :
    Determined δ h (.loop s body k) f result := by
  refine ⟨.loop iter.run tail.run,?_⟩
  intro _ _ other
  cases other with
  | loop steps rest =>
    obtain ⟨rfl,rfl⟩ := iter.unique steps
    exact tail.unique rest

end Determined
end Ecma262.Runtime.ImportSchedule
