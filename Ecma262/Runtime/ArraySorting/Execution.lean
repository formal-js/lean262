module

public import Ecma262.Runtime.ArraySorting.Write
public import Ecma262.Runtime.ArrayMoves.Dense

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySorting
open ReferenceRecords
open Ecma262.Runtime.Sort
open SortDispatch (Admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {policy : Policy} {r : Realm} {cmp recv : Value} {o : ObjectId}
    {h m z : Heap} {out : Outcome Value} {v : Value} {e : Abrupt}
    {n : Nat} {holes : Holes} {mode : Mode} {st : Prepared} {items sorted : List Value}

def indexed (δ : Dispatch) (policy : Policy) (r : Realm) (cmp : Value)
    (o : ObjectId) (n : Nat) (holes : Holes) : Effect (List Value) :=
  followed (gather δ o holes 0 n []) (compared δ policy r o cmp)

theorem indexed_iff :
    SortIndexedProperties δ policy o n (compareObserved r cmp) holes (cmp == .undefined)
      h z answer ↔ indexed δ policy r cmp o n holes h z answer := by
  constructor
  · intro exec
    cases exec with
    | failed fail =>
      exact .inr ⟨_,by rw [← collect_eq]; exact fail,rfl⟩
    | sorted gather sort =>
      exact .inl ⟨_,_,by rw [← collect_eq]; exact gather,compared_iff.mp sort⟩
  · rintro (⟨_,_,read,rest⟩|⟨_,bad,rfl⟩)
    · rw [← collect_eq] at read
      exact .sorted read (compared_iff.mpr rest)
    · rw [← collect_eq] at bad
      exact .failed bad

/-- Array.prototype.sort returns a receiver of length at most 1 before
reading any indexed property. Otherwise the indexed properties are read,
sorted and written back. -/
def operation (δ : Dispatch) (policy : Policy) (r : Realm) (mode : Mode)
    (recv cmp : Value) : Effect Value :=
  followed (setup δ r mode recv cmp) fun st =>
  if mode.returnsEarly st.length then success (.object st.obj) else
  followed (indexed δ policy r cmp st.obj st.length mode.holes) fun sorted =>
    store δ mode st sorted

theorem evaluation_iff :
    Evaluate δ policy r mode recv cmp h z out ↔
      operation δ policy r mode recv cmp h z out := by
  constructor
  · intro exec
    cases exec with
    | prepareError fail => exact .inr ⟨_,by rw [← prepare_eq]; exact fail,rfl⟩
    | early first short =>
      refine .inl ⟨_,_,by rw [← prepare_eq]; exact first,?_⟩
      simp only [short,↓reduceIte]
      exact ⟨rfl,rfl⟩
    | sortError first long fail =>
      refine .inl ⟨_,_,by rw [← prepare_eq]; exact first,?_⟩
      simp only [long,Bool.false_eq_true,↓reduceIte]
      exact .inr ⟨_,indexed_iff.mp fail,rfl⟩
    | write first long sort finish =>
      refine .inl ⟨_,_,by rw [← prepare_eq]; exact first,?_⟩
      simp only [long,Bool.false_eq_true,↓reduceIte]
      exact .inl ⟨_,_,indexed_iff.mp sort,by dsimp only; rw [← write_eq]; exact finish⟩
  · rintro (⟨_,st,first,rest⟩|⟨_,bad,rfl⟩)
    · rw [← prepare_eq] at first
      cases stop : mode.returnsEarly st.length
      · simp only [stop,Bool.false_eq_true,↓reduceIte] at rest
        rcases rest with ⟨_,_,sort,finish⟩|⟨_,bad,rfl⟩
        · rw [← write_eq] at finish
          exact .write first stop (indexed_iff.mpr sort) finish
        · exact .sortError first stop (indexed_iff.mpr bad)
      · simp only [stop,↓reduceIte,success] at rest
        obtain ⟨rfl,rfl⟩ := rest
        exact .early first stop
    · rw [← prepare_eq] at bad
      exact .prepareError bad

/-- A normal completion either returns a short in-place receiver at once
or completes the read, comparison and write-back phases. -/
theorem normal :
    operation δ policy r mode recv cmp h z (.ok v) ↔
      (∃ st, setup δ r mode recv cmp h z (.ok st) ∧ mode.returnsEarly st.length = true ∧
        v = .object st.obj) ∨
      ∃ m st start items after sorted,
        setup δ r mode recv cmp h m (.ok st) ∧ mode.returnsEarly st.length = false ∧
        Reads δ st.obj mode.holes 0 st.length m start items ∧
        compared δ policy r st.obj cmp items start after (.ok sorted) ∧
        ArraySplice.Prefix δ (writes st sorted mode) after z ∧ v = .object st.destination := by
  simp only [operation,followed_ok]
  constructor
  · rintro ⟨m,st,beginSort,rest⟩
    cases stop : mode.returnsEarly st.length
    · simp only [stop,Bool.false_eq_true,↓reduceIte,indexed,OperatorsAudit.followed_assoc] at rest
      simp only [followed_ok,store_ok,gather_ok,List.nil_append] at rest
      obtain ⟨start,items,⟨_,reads,rfl⟩,after,sorted,sort,write⟩ := rest
      exact .inr ⟨_,_,_,_,_,_,beginSort,stop,reads,sort,write⟩
    · simp only [stop,↓reduceIte,success] at rest
      obtain ⟨rfl,eq⟩ := rest
      cases eq
      exact .inl ⟨_,beginSort,stop,rfl⟩
  · rintro (⟨st,beginSort,stop,rfl⟩|⟨_,st,_,_,_,_,beginSort,stop,reads,sort,write⟩)
    · refine ⟨_,st,beginSort,?_⟩
      simp only [stop,↓reduceIte]
      exact ⟨rfl,rfl⟩
    · refine ⟨_,st,beginSort,?_⟩
      simp only [stop,Bool.false_eq_true,↓reduceIte,indexed,OperatorsAudit.followed_assoc]
      simp only [followed_ok,store_ok,gather_ok,List.nil_append]
      exact ⟨_,_,⟨_,reads,rfl⟩,_,_,sort,write⟩

/-- Four failure stages. The early return of a short in-place receiver
cannot fail. A read failure prevents all comparisons.
A comparison failure prevents all write-back. A Set or deletion
failure preserves all earlier writes, in order. -/
theorem abrupt :
    operation δ policy r mode recv cmp h z (.error e) ↔
      setup δ r mode recv cmp h z (.error e) ∨
      ∃ m st, setup δ r mode recv cmp h m (.ok st) ∧ mode.returnsEarly st.length = false ∧
        ((∃ i < st.length, ∃ t vs, Reads δ st.obj mode.holes 0 i m t vs ∧
          fetch δ st.obj mode.holes i t z (.error e)) ∨
        ∃ start items, Reads δ st.obj mode.holes 0 st.length m start items ∧
          (compared δ policy r st.obj cmp items start z (.error e) ∨
          ∃ after sorted, compared δ policy r st.obj cmp items start after (.ok sorted) ∧
            ∃ before x later mid, writes st sorted mode = before ++ x :: later ∧
              ArraySplice.Prefix δ before after mid ∧ ArraySplice.act δ x mid z (.error e))) := by
  simp only [operation,followed_error]
  apply or_congr_right
  apply exists_congr; intro m; apply exists_congr; intro st
  cases stop : mode.returnsEarly st.length
  · simp only [Bool.false_eq_true,↓reduceIte,indexed,OperatorsAudit.followed_assoc]
    simp only [followed_error,store_error,gather_error,Nat.zero_add,gather_ok,List.nil_append]
    simp
  · simp [success]

/-- The original length is the exact number of indexed destinations
on the success path. In-place holes account for exactly the difference
between that length and the number of sorted values. -/
theorem positions (ready : setup δ r mode recv cmp h m (.ok st))
    (reads : Reads δ st.obj mode.holes 0 st.length m start items)
    (done : compared δ policy r st.obj cmp items start z (.ok sorted)) :
    st.length < 2^53 ∧ sorted.length = items.length ∧ sorted.length ≤ st.length ∧
    (mode = .copy → sorted.length = st.length) ∧
    (writes st sorted mode).map destination = List.range' 0 st.length := by
  have len := compared_length done
  have bound : sorted.length ≤ st.length := len ▸ reads.length.1
  have copy : mode = .copy → sorted.length = st.length := by
    intro eq
    subst mode
    exact len.trans (reads.length.2 rfl)
  exact ⟨(prepared ready).1,len,bound,copy,destinations bound copy⟩

theorem body (allowed : Admissible δ policy) (copy : Bool) :
    run δ (sortBuiltin r false copy recv cmp) =
      operation δ policy r (if copy then .copy else .inPlace) recv cmp := by
  funext h z out
  apply propext
  rw [← evaluation_iff]
  exact allowed.iff_evaluation ⟨r,false,if copy then .copy else .inPlace,recv,cmp⟩

/-- The only frame needed for a fresh dense result concerns the new
array itself. Source getters, comparators and ToString can still mutate
the source, its prototypes, or any other part of the heap. -/
structure Unpublished (δ : Dispatch) (r : Realm) (cmp : Value) (st : Prepared) : Prop where
  getter : ArrayMoves.PrivateResult δ st.obj st.destination
  compare : ∀ x y (h z : Heap) answer cell, h.objects st.destination = some cell →
    comparison δ r cmp x y h z (.ok answer) → z.objects st.destination = some cell

private theorem retained {i : Nat} {cell : Cell}
    (fresh : ArrayMoves.PrivateResult δ o a)
    (live : h.objects a = some cell) (reads : Reads δ o .readThrough i n h z items) :
    z.objects a = some cell := by
  induction reads with
  | nil => exact live
  | cons first _ ih =>
    simp only [fetch,ArrayMoves.rendered] at first
    obtain ⟨_,_,read⟩ := first
    obtain ⟨_,_,get,rfl,_⟩ := followed_ok.mp read
    exact ih (fresh _ _ _ _ _ live get)

/-- Every destination definition succeeds on the actual standard
array after a read-through collection and any complete legal comparison
history that leaves the unpublished fresh result private. -/
theorem copy_exact (arrays : TemplateAudit.Arrays δ)
    (fresh : Unpublished δ r cmp st)
    (preparedCopy : setup δ r .copy recv cmp h m (.ok st))
    (reads : Reads δ st.obj .readThrough 0 st.length m start items)
    (ordered : compared δ policy r st.obj cmp items start z (.ok sorted)) :
    ∃ final cell, TemplateAudit.Exact δ z (writeResult .copy st sorted) final (.object st.destination) ∧
      final.objects st.destination = some cell ∧
      StandardConstructors.Array.Contents r.arrayProto st.length sorted cell := by
  obtain ⟨room,initial⟩ := (prepared preparedCopy).2.2 rfl
  have live := retained fresh.getter initial reads
  have len := (compared_length ordered).trans (reads.length.2 rfl)
  apply dense arrays _ room len
  obtain ⟨history,_,pre,stop,legal,_⟩ := ordered
  clear len stop legal
  induction pre with
  | initial => exact live
  | next prior decision call ih =>
    exact fresh.compare _ _ _ _ _ _ ih (by rw [← compare_eq]; exact call)

/-- A missing policy cannot serve as a comparison strategy. This is
already required for the finish decision on an empty input. -/
private def Configured (δ : Dispatch) : {α : Type} → Command α → Prop
  | _, .sortNext .. => δ.sortPolicy ≠ none
  | _, _ => True

private theorem configured {cmd : Command α} (run : Executes δ h cmd z answer) :
    Configured δ cmd := by
  cases run <;> try trivial
  case sortNext chosen => exact fun off => by rw [off] at chosen; contradiction

theorem no_advance (off : δ.sortPolicy = none) {c : Comparison}
    {history : List (Event items.length)} :
    ¬ Runs δ h (SortDispatch.advance o c items history) z answer := by
  intro step
  cases step with
  | step cmd _ => exact configured cmd off

theorem no_policy (off : δ.sortPolicy = none) {c : Comparison} :
    Runs δ h (SortDispatch.indexed o n c holes) z answer ↔
      ∃ e, (∃ i < n, ∃ m vs, Reads δ o holes 0 i h m vs ∧ fetch δ o holes i m z (.error e)) ∧
        answer = .error e := by
  constructor
  · intro run
    rcases SortDispatch.bindCases run with ⟨e,bad,rfl⟩|⟨mid,items,_,loop⟩
    · exact ⟨e,collect_error.mp bad,rfl⟩
    cases loop with
    | loop steps _ =>
      cases steps with
      | stop step | abrupt step | more step _ => exact False.elim (no_advance off step)
  · rintro ⟨e,fail,rfl⟩
    exact Runs.bind_abrupt (collect_error.mpr fail)

end Ecma262.Runtime.ArraySorting
