module

public import Ecma262.Runtime.Invariants

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants

namespace Raw

def empty : Cell := { base := Ordinary.create none }

def invalid (o : ObjectId) : Descriptor := {fields := .accessor (some (some o)) none}

def after (h : Heap) (o : ObjectId) (k : Key) :=
  h.set o {empty with base := empty.base.put k (invalid o).complete}

def events (h : Heap) (o : ObjectId) (k : Key) : List Invocation :=
  [⟨h,after h o k,normal o (.defineOwn k (invalid o)) true⟩,
    ⟨after h o k,after h o k,normal o (.own k) (some (invalid o).complete)⟩]

variable {h : Heap} {o : ObjectId}

theorem self_not_callable (live : h.objects o = some empty) :
    ¬ callable h (some o) := by
  intro yes
  obtain ⟨_,f,b⟩ := yes o rfl
  rw [live] at f
  cases f
  contradiction

theorem bad_descriptor (live : h.objects o = some empty) (k : Key) :
    ¬ wellTyped h (.defineOwn k (invalid o)) :=
  fun w => self_not_callable live w.1

/-- A raw operation that supplies a non-callable object as getter
is outside the domain of the essential method itself. -/
theorem outside (r : Realm) (δ : Dispatch) (live : h.objects o = some empty) (k : Key) :
    ¬ Trace r δ (fun _ => False) h (events h o k) finish := by
  intro run
  exact bad_descriptor live k (run.inputs _ (.head _))

theorem trace_for {δ : Dispatch} (r : Realm) (live : h.objects o = some empty) (k : Key)
    (plain : ∀ {α} (stack : ContextStack) (t : ObjectId) (c : Cell), c.flavor = .ordinary →
      c.typedArray = none → ∀ m : Method α, δ.body stack t c m = ordinaryBody t c m) :
    Trace r δ (rawRealized r δ) h (events h o k) (after h o k) := by
  have hdr : (after h o k).objects o =
      some {empty with base := empty.base.put k (invalid o).complete} := by
    simp [after,Heap.set]
  refine .cons (step := ⟨h,after h o k,normal o (.defineOwn k (invalid o)) true⟩)
    (.inr ⟨rfl,⟨_,live,rfl⟩,Runs.expose_normal _ ?_⟩)
    (.cons (step := ⟨after h o k,after h o k,normal o (.own k) (some (invalid o).complete)⟩)
      (.inr ⟨rfl,⟨_,hdr,rfl⟩,Runs.expose_normal _ ?_⟩) .nil)
  · exact .step (.invoke live (body := saveChange o empty
      (empty.base.defineOwnProperty k (invalid o))) (plain _ _ _ rfl rfl _) (.step (.write live) .done)) .done
  have eq : (empty.base.put k (invalid o).complete).own k = some (invalid o).complete := by
    simp [Ordinary.put]
  exact .step (.invoke hdr (body := .done (some (invalid o).complete))
    (by rw [plain _ _ _ rfl rfl]
        change some (Program.done ((empty.base.put k (invalid o).complete).own k)) = _
        rw [eq]) .done) .done

/-- This is a counterexample to unrestricted quantification over raw
Lean inputs, not to ECMAScript. The invalid self getter can be installed,
then observed as an accessor whose getter is not callable. -/
theorem unrestricted_for {δ : Dispatch} (r : Realm) (live : h.objects o = some empty) (k : Key)
    (plain : ∀ {α} (stack : ContextStack) (t : ObjectId) (c : Cell), c.flavor = .ordinary →
      c.typedArray = none → ∀ m : Method α, δ.body stack t c m = ordinaryBody t c m) :
    ¬ essentialInvariants r δ h (rawRealized r δ) := by
  intro laws
  have respect := (laws _ _ (trace_for r live k plain)).1
  have notcall := respect.2.2.1.2.1.1
  obtain ⟨c,hc,call⟩ := notcall o rfl
  simp [after,Heap.set] at hc
  cases hc
  contradiction

theorem trace (r : Realm) (live : h.objects o = some empty) (k : Key) :
    Trace r basic (rawRealized r basic) h (events h o k) (after h o k) := by
  apply trace_for r live
  intro α stack t c f _ m
  simp [basic,f]

theorem unrestricted (r : Realm) (live : h.objects o = some empty) (k : Key) :
    ¬ essentialInvariants r basic h (rawRealized r basic) := by
  apply unrestricted_for r live k
  intro α stack t c f _ m
  simp [basic,f]

theorem unrestricted_ecma (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (live : h.objects o = some empty) (k : Key) :
    ¬ essentialInvariants r (ecmaDispatch r opts host sort) h
      (rawRealized r (ecmaDispatch r opts host sort)) := by
  apply unrestricted_for r live k
  intro α stack t c f tA m
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,f,tA]

end Raw
end Ecma262.Runtime.InvariantAudit
