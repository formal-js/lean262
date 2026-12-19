import Ecma262.Runtime.StableSort
import Checks.Sort

namespace Checks.StableSort

open Ecma262 Ecma262.Runtime Ecma262.Runtime.Sort Ecma262.Runtime.SortDispatch
open Ecma262.Runtime.StableSort
set_option maxRecDepth 4096
set_option exponentiation.threshold 2200

variable (δ : Dispatch) (r : Realm) (obj : ObjectId) (h : Heap)

/-- The odd original positions form the first equivalence class. All
ties use -0. The inverse map lists the precise original occurrences. -/
def twoClasses : Matrix 4 := fun i j =>
  if i.val % 2 = j.val % 2 then .negZero else .inf (i.val % 2 = 1)

theorem stable_occurrences :
    List.ofFn (fun i => ((algorithm 4).eval twoClasses).original i |>.val) = [1,3,0,2] := rfl

theorem forward_positions :
    List.ofFn (fun i => ((algorithm 4).eval twoClasses).position i |>.val) = [2,0,3,1] := rfl

theorem permuted_numbers :
    let numbers : List Number := [.nan,.zero,.negZero,.nan,.zero]
    let comp : Matrix numbers.length :=
      fun i j => TypedFn.compareNumbers (numbers.get i) (numbers.get j)
    List.ofFn (fun i => ((algorithm numbers.length).eval comp).original i |>.val) =
      [2,1,4,0,3] := rfl

theorem tie_execution :
    Repeats (install δ) h [] (advance obj (compareObserved r .undefined) Checks.Sort.ties)
      h (.ok Checks.Sort.ties) := by
  refine ofSchedule (policy := policy) (start := h) (defaultArray := true) rfl ?_
  have trace := Prefix.initial (δ := install δ) (policy := policy) (obj := obj)
    (cmp := compareObserved r .undefined) (items := Checks.Sort.ties) (start := h)
  have answer : Runs (install δ) h (compareObserved r .undefined (.string (lit "null")) .null)
      h (.ok Checks.Sort.tieObservation) := .done
  have prior := Prefix.next (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩) trace rfl answer
  refine .next (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩) rfl answer ?_
  refine .finish (π := ((algorithm _).eval (fun _ _ => .zero))) rfl ?_
  exact legal _ _ _ prior rfl

theorem typed_swap :
    Repeats (install δ) h [] (advance obj (TypedFn.compareObserved r .undefined)
      [.number .zero,.number .negZero]) h (.ok [.number .negZero,.number .zero]) := by
  refine ofSchedule (policy := policy) (start := h) (defaultArray := false) rfl ?_
  have trace := Prefix.initial (δ := install δ) (policy := policy) (obj := obj)
    (cmp := TypedFn.compareObserved r .undefined)
    (items := [.number .zero,.number .negZero]) (start := h)
  have answer : Runs (install δ) h
      (TypedFn.compareObserved r .undefined (.number .negZero) (.number .zero))
      h (.ok ⟨Number.one.unaryMinus,none⟩) := .done
  have prior := Prefix.next (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩) trace rfl answer
  refine .next (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩) rfl answer ?_
  refine .finish (π := ((algorithm _).eval (fun _ _ => Number.one.unaryMinus))) rfl ?_
  exact legal _ _ _ prior rfl

/-- The suffix comparison succeeds. Inserting a Symbol then fails,
and no further comparison or write occurs. -/
theorem second_throws (s : SymbolId) :
    Runs (install δ) h (Program.repeatFrom [] (advance obj (compareObserved r .undefined)
      [.symbol s,.null,.string (lit "null")])) h (.error (.fault .typeError)) := by
  refine .loop (ofSchedule (policy := policy) (start := h) (defaultArray := true) rfl ?_) .done
  refine .next (i := ⟨2,by simp⟩) (j := ⟨1,by simp⟩)
    (obs := Checks.Sort.tieObservation) rfl .done ?_
  exact .abrupt (i := ⟨1,by simp⟩) (j := ⟨0,by simp⟩) rfl .done


/- An actual CompareArrayElements example where not every possible pair has
a derivation. A callable with an unavailable [[Call]] body cannot be run on
(null,null). Comparing null to undefined bypasses the call. -/
namespace Partial

def input : List Value := [.undefined,.null]

def reference : Table
  | .undefined,.null => .one
  | .null,.undefined => Number.one.unaryMinus
  | _,_ => .zero

theorem laws : Laws input reference := by
  constructor <;> simp [input,zero,neg,pos] <;> decide

variable {δ : Dispatch} {h : Heap} {cb : ObjectId} {cell : Cell}
    (found : h.objects cb = some cell) (callable : cell.callable = true)
    (missing : δ.body h.contexts cb cell (.call .undefined [.null,.null]) = none)

private def ObservationOf (δ : Dispatch) (h h' : Heap) :
    {α : Type} → Command α → Outcome α → Prop
  | _,.read id,out => ∃ c, h.objects id = some c ∧ h' = h ∧ out = .ok c
  | _,.invoke id method,_ => ∃ c body,
      h.objects id = some c ∧ δ.body h.contexts id c method = some body
  | _,_,_ => True

private theorem observe {cmd : Command α} {out : Outcome α} {h' : Heap}
    (step : Executes δ h cmd h' out) : ObservationOf δ h h' cmd out := by
  cases step <;> try trivial
  case read got => exact ⟨_,got,rfl,rfl⟩
  case invoke got body _ => exact ⟨_,_,got,body⟩

include found callable missing

theorem unavailable (h' : Heap) (out : Outcome Observation) :
    ¬Runs δ h (compareObserved r (.object cb) .null .null) h' out := by
  intro run
  cases run with
  | step reading rest =>
    obtain ⟨_,got,rfl,rfl⟩ := observe reading
    cases Option.some.inj (found.symm.trans got)
    simp only [Program.bind,callable,↓reduceIte] at rest
    cases rest with
    | step invocation tail =>
      obtain ⟨_,_,readAgain,body⟩ := observe invocation
      cases Option.some.inj (found.symm.trans readAgain)
      rw [missing] at body
      contradiction

theorem result {x y : Value} (hx : x ∈ input) (hy : y ∈ input)
    {h' : Heap} {out : Outcome Observation}
    (run : Runs δ h (compareObserved r (.object cb) x y) h' out) :
    h' = h ∧ out = .ok ⟨reference x y,none⟩ := by
  simp [input] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · cases run; exact ⟨rfl,rfl⟩
  · cases run; exact ⟨rfl,rfl⟩
  · cases run; exact ⟨rfl,rfl⟩
  · exact False.elim (unavailable r found callable missing _ _ run)

theorem unchanged {h' : Heap}
    (reachable : Reachable δ (compareObserved r (.object cb)) input h h') : h' = h := by
  induction reachable with
  | initial => rfl
  | next prior hx hy run ih =>
    subst_vars
    exact (result r found callable missing hx hy run).1

theorem compatible :
    Compatible δ obj (compareObserved r (.object cb)) input h reference := by
  refine ⟨laws,?_,?_⟩
  · intro current reaches x hx y hy after out run
    cases unchanged r found callable missing reaches
    exact ⟨_,(result r found callable missing hx hy run).2,rfl⟩
  · intro current reaches x hx y hy target chain after out report
    cases unchanged r found callable missing reaches
    simp [input] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · cases report
    · cases report
    · cases report
    · exact unavailable r found callable missing _ _ (Checks.Sort.modified_runs report)

theorem incomplete :
    ¬∃ f, Consistent δ obj (compareObserved r (.object cb)) input h f := by
  rintro ⟨f,ok⟩
  obtain ⟨after,obs,run⟩ := ok.total h .initial .null (by simp [input]) .null (by simp [input])
  exact unavailable r found callable missing after _ run

theorem must_swap (history : List (Event input.length)) :
    ¬Allowed δ obj (compareObserved r (.object cb)) input h false history (.identity _) := by
  intro order
  cases order with
  | stable c _ => exact incomplete r obj found callable missing ⟨_,c⟩
  | inconsistent bad => exact bad ⟨_,compatible r obj found callable missing⟩
  | changing deflt _ => contradiction
  | partialTable _ _ proof =>
    have sorted := proof _ (compatible r obj found callable missing)
    have swap := sorted.before ⟨1,by decide⟩ ⟨0,by decide⟩ rfl
    exact (by decide : ¬(⟨1,by decide⟩ : Fin input.length) < ⟨0,by decide⟩) swap

omit found callable missing in
theorem runs :
    Repeats (install δ) h [] (advance obj (compareObserved r (.object cb)) input)
      h (.ok [.null,.undefined]) := by
  refine ofSchedule (policy := policy) (start := h) (defaultArray := false) rfl ?_
  have trace := Prefix.initial (δ := install δ) (policy := policy) (obj := obj)
    (cmp := compareObserved r (.object cb)) (items := input) (start := h)
  have answer : Runs (install δ) h (compareObserved r (.object cb) .null .undefined)
      h (.ok ⟨Number.one.unaryMinus,none⟩) := .done
  have prior := Prefix.next (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩) trace rfl answer
  refine .next (i := ⟨1,by decide⟩) (j := ⟨0,by decide⟩) rfl answer ?_
  refine .finish (π := ((algorithm _).eval (table input reference))) rfl ?_
  exact legal _ _ _ prior rfl

end Partial
end Checks.StableSort
