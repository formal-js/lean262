module

public import Ecma262.Runtime.TypedMethods
public import Ecma262.Runtime.Laws

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime
namespace SortDispatch
open Ecma262.Runtime.Sort

/-- The implementation supplies only the next decision. Every comparison
is still performed by the ordinary interpreter, with its actual effects.
The newest observation is prepended only on normal completion. -/
def respond (cmp : Comparison) (items : List Value) (history : List (Event items.length))
    (decision : Decision items.length) :
    Program (List (Event items.length) ⊕ List Value) := do
  match decision with
  | .finish π => return .inr (permute items π)
  | .compare i j =>
    let obs ← cmp (items.get i) (items.get j)
    return .inl (⟨i,j,obs⟩ :: history)

def advance (obj : ObjectId) (cmp : Comparison) (items : List Value)
    (history : List (Event items.length)) :
    Program (List (Event items.length) ⊕ List Value) :=
  Program.bind (.issue (.sortNext obj items history)) (respond cmp items history)

def indexed (obj : ObjectId) (length : Nat) (cmp : Comparison) (holes : Holes) :
    Program (List Value) := do
  let items ← collect obj length holes
  Program.repeatFrom [] (advance obj cmp items)

/-- An actual prefix of the chosen schedule. The order requirements are
checked at the instant of finishing, including if write-back later throws. -/
inductive Prefix (δ : Dispatch) (policy : Policy) (obj : ObjectId) (cmp : Comparison)
    (items : List Value) (start : Heap) : Heap → List (Event items.length) → Prop where
  | initial : Prefix δ policy obj cmp items start start []
  | next (prior : Prefix δ policy obj cmp items start h history)
      (decision : policy.next obj items h history = .compare i j)
      (run : Runs δ h (cmp (items.get i) (items.get j)) h' (.ok obs)) :
      Prefix δ policy obj cmp items start h' (⟨i,j,obs⟩ :: history)

def LegalAt (δ : Dispatch) (policy : Policy) (obj : ObjectId) (cmp : Comparison)
    (items : List Value) (start : Heap) (defaultArray : Bool) : Prop :=
  ∀ h history π, Prefix δ policy obj cmp items start h history →
    policy.next obj items h history = .finish π →
    Allowed δ obj cmp items start defaultArray history π

structure Request where
  realm : Realm
  typed : Bool
  mode : Mode
  recv : Value
  comparator : Value

namespace Request

def setup (q : Request) : Program Prepared :=
  if q.typed then TypedFn.prepareSort q.realm q.mode q.recv q.comparator
  else prepare q.realm q.mode q.recv q.comparator

def compare (q : Request) : Comparison :=
  if q.typed then TypedFn.compareObserved q.realm q.comparator
  else compareObserved q.realm q.comparator

def holes (q : Request) : Holes := if q.typed then .readThrough else q.mode.holes
def defaultArray (q : Request) : Bool := !q.typed && q.comparator == .undefined

def write (q : Request) (st : Prepared) (items : List Value) : Program Value :=
  if q.typed then TypedFn.writeList q.realm st.destination items
  else writeResult q.mode st items

/-- Only Array.prototype.sort has the step returning a receiver of
length at most 1 unchanged. The TypedArray methods and toSorted sort. -/
def returnsEarly (q : Request) (st : Prepared) : Bool :=
  !q.typed && q.mode.returnsEarly st.length

def execute (q : Request) : Program Value := do
  let st ← q.setup
  if q.returnsEarly st then pure (.object st.obj)
  else
    let sorted ← indexed st.obj st.length q.compare q.holes
    q.write st sorted

def evaluation (q : Request) (δ : Dispatch) (policy : Policy) :
    Heap → Heap → Outcome Value → Prop :=
  if q.typed then TypedFn.SortEvaluation δ policy q.realm q.mode q.recv q.comparator
  else Evaluate δ policy q.realm q.mode q.recv q.comparator

def legal (q : Request) (δ : Dispatch) (policy : Policy) (h : Heap) : Prop :=
  ∀ h₁ st, Runs δ h q.setup h₁ (.ok st) →
    ∀ h₂ items, Runs δ h₁ (collect st.obj st.length q.holes) h₂ (.ok items) →
      LegalAt δ policy st.obj q.compare items h₂ q.defaultArray

end Request

/-- An implementation condition on the dispatch, not an inductive premise
of Runs: consistency contains negative occurrences of the run relation.
The same dispatch interprets every comparison and all nested invocations. -/
structure Admissible (δ : Dispatch) (policy : Policy) : Prop where
  installed : δ.sortPolicy = some policy
  legal : ∀ q : Request, ∀ h, q.legal δ policy h

variable {δ : Dispatch} {policy : Policy} {obj : ObjectId} {cmp : Comparison}
  {items : List Value} {h h' start : Heap} {history : List (Event items.length)}
  {defaultArray : Bool}

/-- Inversion for programs with a normal-completion continuation. -/
theorem bindCases {p : Program α} {k : α → Program β} {result : Outcome β}
    (run : Runs δ h (Program.bind p k) h' result) :
    (∃ err, Runs δ h p h' (.error err) ∧ result = .error err) ∨
    ∃ mid x, Runs δ h p mid (.ok x) ∧ Runs δ mid (k x) h' result := by
  induction p generalizing h with
  | endWith outcome =>
    cases outcome with
    | ok x => exact .inr ⟨h,x,.done,run⟩
    | error e =>
      change Runs δ h (.endWith (.error e)) h' result at run
      cases run
      exact .inl ⟨e,.done,rfl⟩
  | step op next ih =>
    cases run with
    | step cmd tail =>
      rcases ih _ tail with ⟨e,first,rfl⟩ | ⟨mid,x,first,rest⟩
      · exact .inl ⟨e,.step cmd first,rfl⟩
      · exact .inr ⟨mid,x,.step cmd first,rest⟩
  | saveGenerator g ctx task next _ ih =>
    cases run with
    | saveGenerator fresh tail =>
      rcases ih _ tail with ⟨e,first,rfl⟩ | ⟨mid,x,first,rest⟩
      · exact .inl ⟨e,.saveGenerator fresh first,rfl⟩
      · exact .inr ⟨mid,x,.saveGenerator fresh first,rest⟩
  | startAsync ctx cap task next _ ih =>
    cases run with
    | startAsync start tail =>
      rcases ih _ tail with ⟨e,first,rfl⟩ | ⟨mid,x,first,rest⟩
      · exact .inl ⟨e,.startAsync start first,rfl⟩
      · exact .inr ⟨mid,x,.startAsync start first,rest⟩
  | loop state body next _ ih =>
    cases run with
    | loop steps tail =>
      rcases ih _ tail with ⟨e,first,rfl⟩ | ⟨mid,x,first,rest⟩
      · exact .inl ⟨e,.loop steps first,rfl⟩
      · exact .inr ⟨mid,x,.loop steps first,rest⟩

/-- Eliminate the dependent command index before specializing to a sort
decision. Selecting a decision never mutates the heap. -/
private def Projection (policy : Policy) (h h' : Heap) :
    {α : Type} → Command α → Outcome α → Prop
  | _,.sortNext obj items history,out =>
      h' = h ∧ out = .ok (policy.next obj items h history)
  | _,_,_ => True

private theorem project (installed : δ.sortPolicy = some policy)
    (step : Executes δ h cmd h' out) : Projection policy h h' cmd out := by
  cases step <;> try trivial
  case sortNext chosen =>
    cases Option.some.inj (chosen.symm.trans installed)
    exact ⟨rfl,rfl⟩

theorem advance_iff (installed : δ.sortPolicy = some policy) :
    Runs δ h (advance obj cmp items history) h' out ↔
      Runs δ h (respond cmp items history (policy.next obj items h history)) h' out := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := project installed cmd
      exact tail
  · exact fun run => .step (.sortNext installed) run

inductive View (δ : Dispatch) (policy : Policy) (obj : ObjectId) (cmp : Comparison)
    (items : List Value) (h : Heap) (history : List (Event items.length)) :
    Heap → Outcome (List (Event items.length) ⊕ List Value) → Prop where
  | finish (decision : policy.next obj items h history = .finish π) :
      View δ policy obj cmp items h history h (.ok (.inr (permute items π)))
  | abrupt (decision : policy.next obj items h history = .compare i j)
      (run : Runs δ h (cmp (items.get i) (items.get j)) afterHeap (.error err)) :
      View δ policy obj cmp items h history afterHeap (.error err)
  | next (decision : policy.next obj items h history = .compare i j)
      (run : Runs δ h (cmp (items.get i) (items.get j)) afterHeap (.ok obs)) :
      View δ policy obj cmp items h history afterHeap (.ok (.inl (⟨i,j,obs⟩ :: history)))

theorem view (installed : δ.sortPolicy = some policy)
    (run : Runs δ h (advance obj cmp items history) h' out) :
    View δ policy obj cmp items h history h' out := by
  rw [advance_iff installed] at run
  cases d : policy.next obj items h history with
  | finish π =>
    rw [d] at run
    cases run
    exact .finish d
  | compare i j =>
    rw [d] at run
    rcases bindCases run with ⟨e,first,rfl⟩ | ⟨mid,x,first,rest⟩
    · exact .abrupt d first
    · cases rest
      exact .next d first

theorem ofSchedule (installed : δ.sortPolicy = some policy)
    (schedule : Schedule δ policy obj cmp items start defaultArray h history h' result) :
    Repeats δ h history (advance obj cmp items) h' result := by
  induction schedule with
  | finish d _ =>
    refine .stop ?_
    rw [advance_iff installed,d]
    exact .done
  | abrupt d run =>
    refine .abrupt ?_
    rw [advance_iff installed,d]
    exact Runs.bind_abrupt run
  | next d run _ ih =>
    refine .more ?_ ih
    rw [advance_iff installed,d]
    exact Runs.bind_normal run .done

private theorem repeatsInduction {σ β : Type} {h h' : Heap} {s : σ}
    {body : σ → Program (σ ⊕ β)} {out : Outcome β}
    (motive : Heap → σ → Heap → Outcome β → Prop)
    (stop : ∀ {x y state result}, Runs δ x (body state) y (.ok (.inr result)) →
      motive x state y (.ok result))
    (abrupt : ∀ {x y state err}, Runs δ x (body state) y (.error err) →
      motive x state y (.error err))
    (more : ∀ {x y z state next result}, Runs δ x (body state) y (.ok (.inl next)) →
      motive y next z result → motive x state z result)
    (steps : Repeats δ h s body h' out) : motive h s h' out := by
  revert motive
  induction steps using Repeats.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True) with
  | stop run _ => exact fun _ stop _ _ => stop run
  | abrupt run _ => exact fun _ _ abrupt _ => abrupt run
  | more run _ _ ih => exact fun motive stop abrupt more => more run (ih motive stop abrupt more)
  | _ => trivial

theorem toSchedule (installed : δ.sortPolicy = some policy)
    (legal : LegalAt δ policy obj cmp items start defaultArray)
    (prior : Prefix δ policy obj cmp items start h history)
    (steps : Repeats δ h history (advance obj cmp items) h' result) :
    Schedule δ policy obj cmp items start defaultArray h history h' result := by
  revert prior
  refine repeatsInduction
    (fun x hist y out => Prefix δ policy obj cmp items start x hist →
      Schedule δ policy obj cmp items start defaultArray x hist y out) ?_ ?_ ?_ steps
  · intro x y hist result run prior
    cases view installed run with
    | finish decision => exact .finish decision (legal _ _ _ prior decision)
  · intro x y hist err run prior
    cases view installed run with
    | abrupt d failure => exact .abrupt d failure
  · intro x y z hist next result run ih prior
    cases view installed run with
    | next d call => exact .next d call (ih (.next prior d call))

theorem ofIndexed (installed : δ.sortPolicy = some policy)
    (sort : SortIndexedProperties δ policy obj len cmp holes defaultArray h h' out) :
    Runs δ h (indexed obj len cmp holes) h' out := by
  cases sort with
  | failed failure => exact Runs.bind_abrupt failure
  | sorted collect sort => exact Runs.bind_normal collect (.loop (ofSchedule installed sort) .done)

theorem toIndexed (installed : δ.sortPolicy = some policy)
    (legal : ∀ mid items, Runs δ h (collect obj len holes) mid (.ok items) →
      LegalAt δ policy obj cmp items mid defaultArray)
    (run : Runs δ h (indexed obj len cmp holes) h' out) :
    SortIndexedProperties δ policy obj len cmp holes defaultArray h h' out := by
  rcases bindCases run with ⟨e,failure,rfl⟩ | ⟨mid,items,read,loop⟩
  · exact .failed failure
  · cases loop with
    | loop steps tail =>
      cases tail
      exact .sorted read (toSchedule installed (legal _ _ read) .initial steps)

theorem Request.ofEvaluation {q : Request} (installed : δ.sortPolicy = some policy)
    (eval : q.evaluation δ policy h h' out) : Runs δ h q.execute h' out := by
  rcases q with ⟨r,typed,m,recv,comparator⟩
  cases typed <;> simp only [Request.evaluation, Bool.false_eq_true, ↓reduceIte] at eval
  · cases eval with
    | prepareError failure => exact Runs.bind_abrupt failure
    | early setup short =>
      refine Runs.bind_normal setup ?_
      simp only [Request.returnsEarly,Bool.not_false,Bool.true_and,short,↓reduceIte]
      exact .done
    | sortError setup long failure =>
      refine Runs.bind_normal setup ?_
      simp only [Request.returnsEarly,Bool.not_false,Bool.true_and,long,Bool.false_eq_true,
        ↓reduceIte]
      exact Runs.bind_abrupt (ofIndexed installed failure)
    | write setup long sort finish =>
      refine Runs.bind_normal setup ?_
      simp only [Request.returnsEarly,Bool.not_false,Bool.true_and,long,Bool.false_eq_true,
        ↓reduceIte]
      exact Runs.bind_normal (ofIndexed installed sort) finish
  · cases eval with
    | prepareError failure => exact Runs.bind_abrupt failure
    | sortError setup failure =>
      refine Runs.bind_normal setup ?_
      simp only [Request.returnsEarly,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact Runs.bind_abrupt (ofIndexed installed failure)
    | write setup sort finish =>
      refine Runs.bind_normal setup ?_
      simp only [Request.returnsEarly,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact Runs.bind_normal (ofIndexed installed sort) finish

theorem Request.toEvaluation {q : Request} (installed : δ.sortPolicy = some policy)
    (legal : q.legal δ policy h) (run : Runs δ h q.execute h' out) :
    q.evaluation δ policy h h' out := by
  rcases bindCases run with ⟨e,failure,rfl⟩ | ⟨mid,st,setup,rest⟩
  · rcases q with ⟨r,typed,m,recv,comparator⟩
    cases typed <;> exact .prepareError failure
  · have legalHere := legal mid st setup
    rcases q with ⟨r,typed,m,recv,comparator⟩
    cases stop : Request.returnsEarly ⟨r,typed,m,recv,comparator⟩ st
    · simp only [stop,Bool.false_eq_true,↓reduceIte] at rest
      have long : typed = false → m.returnsEarly st.length = false := by
        rintro rfl; simpa [Request.returnsEarly] using stop
      rcases bindCases rest with ⟨e,failure,rfl⟩ | ⟨afterSort,sorted,sort,finish⟩
      · have failed := toIndexed installed legalHere failure
        cases typed
        · exact .sortError setup (long rfl) failed
        · exact .sortError setup failed
      · have scheduled := toIndexed installed legalHere sort
        cases typed
        · exact .write setup (long rfl) scheduled finish
        · exact .write setup scheduled finish
    · simp only [stop,↓reduceIte] at rest
      cases rest
      cases typed
      · exact .early setup (by simpa [Request.returnsEarly] using stop)
      · simp [Request.returnsEarly] at stop

theorem Admissible.iff_evaluation (valid : Admissible δ policy) (q : Request) :
    Runs δ h q.execute h' out ↔ q.evaluation δ policy h h' out :=
  ⟨Request.toEvaluation valid.installed (valid.legal q h), Request.ofEvaluation valid.installed⟩

end SortDispatch

def sortBuiltin (r : Realm) (typed copy : Bool) (recv comparator : Value) : Program Value :=
  SortDispatch.Request.execute ⟨r,typed,if copy then .copy else .inPlace,recv,comparator⟩

theorem SortDispatch.Admissible.sortBuiltin_iff {δ : Dispatch} {policy : Sort.Policy}
    (valid : Admissible δ policy) (r : Realm) (typed copy : Bool) (recv comparator : Value) :
    Runs δ h (sortBuiltin r typed copy recv comparator) h' out ↔
    (if typed then
      if copy then TypedFn.toSorted δ policy r recv comparator h h' out
      else TypedFn.sort δ policy r recv comparator h h' out
    else
      if copy then Sort.ArrayToSorted δ policy r recv comparator h h' out
      else Sort.ArraySort δ policy r recv comparator h h' out) := by
  have bridge := valid.iff_evaluation (h := h) (h' := h') (out := out)
    ⟨r,typed,if copy then .copy else .inPlace,recv,comparator⟩
  cases typed <;> cases copy <;> exact bridge

end Ecma262.Runtime
