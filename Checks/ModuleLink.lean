import Ecma262.Runtime.ModuleLink

namespace Checks.ModuleLink
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ModuleLink

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {h : Heap} (r : Realm)
  (init syn : ModuleId → Program Unit)

def a : ModuleId := ⟨0⟩
def b : ModuleId := ⟨1⟩
def c : ModuleId := ⟨2⟩

def first : Grammar.ModuleRequest := {specifier := ⟨[65],by decide⟩}
def second : Grammar.ModuleRequest := {specifier := ⟨[66],by decide⟩}

def source (edges : List Grammar.LoadedModuleRequest) : ModuleRecord :=
  {realm := r, code := .source (.production .Module [] (fun _ => false) [])
    {requests := edges.map (·.toModuleRequest)} false, loaded := edges, status := .unlinked}

def active (x : ModuleRecord) (i : Nat) : ModuleRecord :=
  {x with status := .linking, dfsAncestorIndex := some i}

def linked (x : ModuleRecord) : ModuleRecord := {x with status := .linked}

theorem already_linked (m : ModuleId) (live : h.modules m = some (linked (source r []))) :
    Runs δ h (moduleLink init syn m) h (.ok ()) := by
  refine .step (.readModule live) ?_
  refine .loop (h' := h) (response := .ok ([], .ok 0)) ?_ ?_
  case refine_2 => refine .step (.readModule live) ?_; exact .done
  exact .more (.step (.readModule live) .done) (.stop .done)

theorem synthetic_throw (m : ModuleId) (e : Abrupt) (stack : List ModuleId) (i : Nat)
    (live : h.modules m = some {realm := r, code := .synthetic [] 0}) :
    Runs δ h (innerModuleLinking init (fun _ => .fail e) m stack i) h (.ok (stack, .error e)) := by
  refine .loop ?_ .done
  refine .stop (.step (.readModule live) ?_)
  change Runs δ h (.endWith (.ok ((Sum.inr (stack.reverse.reverse, .error e) : State ⊕ Reply)))) h _
  rw [List.reverse_reverse]
  exact .done

theorem synthetic_normal (m : ModuleId) (stack : List ModuleId) (i : Nat)
    (live : h.modules m = some {realm := r, code := .synthetic [] 0}) :
    Runs δ h (innerModuleLinking init (fun _ => pure ()) m stack i) h (.ok (stack, .ok i)) := by
  refine .loop ?_ .done
  refine .more (.step (.readModule live) .done) ?_
  refine .stop ?_
  change Runs δ h (.endWith (.ok (Sum.inr (stack.reverse.reverse, .ok i) : State ⊕ Reply))) h _
  rw [List.reverse_reverse]
  exact .done

/-- Initializing a module may populate its environment. Finishing the SCC
must not overwrite this with an older module record. -/
theorem keeps_environment (env : EnvId) (m : ModuleId) (live : h.modules m = some (source r [])) :
    let x := active (source r []) 0
    let y := {x with environment := some env}
    Runs δ h (moduleLink (fun n => writeModule n y) syn m)
      (((h.setModule m x).setModule m y).setModule m (linked y)) (.ok ()) := by
  intro x y
  have written : (h.setModule m x).modules m = some x := by simp [Heap.setModule]
  have initialized : ((h.setModule m x).setModule m y).modules m = some y := by simp [Heap.setModule]
  have finished : (((h.setModule m x).setModule m y).setModule m (linked y)).modules m =
      some (linked y) := by simp [Heap.setModule]
  refine .step (.readModule live) ?_
  refine .loop (h' := ((h.setModule m x).setModule m y).setModule m (linked y))
    (response := .ok ([],.ok 1)) ?_ ?_
  case refine_2 => refine .step (.readModule finished) ?_; exact .done
  refine .more (.step (.readModule live) (.step (.writeModule live) .done)) ?_
  refine .more (next := ⟨[],[],1⟩) (h' := ((h.setModule m x).setModule m y).setModule m (linked y)) ?_ ?_
  · refine .step (.writeModule written) ?_
    refine .step (.readModule initialized) ?_
    refine .step .resolve ?_
    simp only [Program.bind, List.count_cons_self, Nat.zero_add,
      ne_eq, Nat.lt_irrefl, ↓reduceIte, closeComponent]
    refine .step (.readModule initialized) ?_
    refine .step (.writeModule initialized) ?_
    simp only [Program.bind]
    exact .done
  exact .stop .done

def ma := source r [⟨first,b⟩]
def mb := source r [⟨first,a⟩]

def cycleResult (base : Heap) : Heap :=
  let x := active (ma r) 0
  let y := active (mb r) 1
  let z := active (mb r) 0
  (((((base.setModule a x).setModule b y).setModule b z).setModule a x).setModule b (linked z)).setModule a (linked x)

/-- A → B → A. B lowers its ancestor index from 1 to 0 and stays on the
stack until A is initialized. Both members are popped at A. -/
theorem cycle_success (ha : h.modules a = some (ma r)) (hb : h.modules b = some (mb r)) :
    Runs δ h (moduleLink (fun _ => pure ()) syn a) (cycleResult r h) (.ok ()) := by
  refine .step (.readModule ha) ?_
  refine .loop (h' := cycleResult r h) (response := .ok ([],.ok 2)) ?_ ?_
  case refine_2 => refine .step (.readModule rfl) ?_; exact .done
  refine .more (.step (.readModule ha) (.step (.writeModule ha) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule hb) (.step (.writeModule hb) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) .done) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step .resolve (.step .resolve (.step (.writeModule rfl) .done))))) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step .resolve (.step .resolve (.step (.writeModule rfl) .done))))) ?_
  refine .more (.step (.readModule rfl) (.step .resolve
    (.step (.readModule rfl) (.step (.writeModule rfl)
      (.step (.readModule rfl) (.step (.writeModule rfl) .done)))))) ?_
  exact .stop .done

def maWithC := source r [⟨first,b⟩,⟨second,c⟩]

def beforeThrow (base : Heap) : Heap :=
  let x := active (maWithC r) 0
  let y := active (mb r) 1
  let z := active (mb r) 0
  let leaf := active (source r []) 2
  let cycle := (((base.setModule a x).setModule b y).setModule b z).setModule a x
  (cycle.setModule c leaf).setModule c (linked leaf)

def afterThrow (base : Heap) : Heap :=
  let resetA := {active (maWithC r) 0 with status := ModuleStatus.unlinked}
  let resetB := {active (mb r) 0 with status := ModuleStatus.unlinked}
  ((beforeThrow r base).setModule a resetA).setModule b resetB

/-- A imports B and C, B imports A. Initialization of A throws after C
has completed. The traversal retains both active modules for rollback. -/
theorem cycle_throw (ha : h.modules a = some (maWithC r)) (hb : h.modules b = some (mb r))
    (hc : h.modules c = some (source r [])) (e : Abrupt) :
    Runs δ h (moduleLink (fun m => if m = a then .fail e else pure ()) syn a)
      (afterThrow r h) (.error e) := by
  refine .step (.readModule ha) ?_
  refine .loop (h' := beforeThrow r h) (response := .ok ([a,b],.error e)) ?_ ?_
  case refine_2 =>
    refine .step (.readModule rfl) ?_
    refine .step (.writeModule rfl) ?_
    refine .step (.readModule rfl) ?_
    refine .step (.writeModule rfl) ?_
    refine .step (.readModule rfl) ?_
    exact .done
  refine .more (.step (.readModule ha) (.step (.writeModule ha) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule hb) (.step (.writeModule hb) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) .done) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step .resolve (.step .resolve (.step (.writeModule rfl) .done))))) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step .resolve (.step .resolve (.step (.writeModule rfl) .done))))) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule hc) (.step (.writeModule hc) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve
    (.step (.readModule rfl) (.step (.writeModule rfl) .done)))) ?_
  refine .more (.step (.readModule rfl) .done) ?_
  exact .stop .done

theorem rollback_outcome :
    ((afterThrow r h).modules a).map (·.status) = some .unlinked ∧
    ((afterThrow r h).modules b).map (·.status) = some .unlinked ∧
    ((afterThrow r h).modules c).map (·.status) = some .linked :=
  ⟨rfl,rfl,rfl⟩

end Checks.ModuleLink
