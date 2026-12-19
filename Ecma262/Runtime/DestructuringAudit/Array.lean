module

public import Ecma262.Runtime.DestructuringAudit.Rest

@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit
open ReferenceRecords ArgumentAudit

variable {δ : Dispatch} {r : Realm} {strict : Bool} {env : Option EnvId}
    {it : IteratorRecord} {h final : Heap}

/-- Sequence actions on a single Iterator Record. An abrupt completion
stops the rest of the list but preserves the final [[Done]] flag. -/
def thenIterator (work : Effect Result) (next : IteratorRecord → Effect Result) : Effect Result :=
  followed work fun
    | (last,.error err) => success (last,.error err)
    | (last,.ok ()) => next last

def entries (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (trailing : Nat) (rest : Option PatternTarget) :
    List PatternEntry → IteratorRecord → Effect Result
  | [], current =>
    thenIterator (skip δ r current trailing) fun last =>
      match rest with
      | some t => restElement δ r strict env last t
      | none => success (last,.ok ())
  | entry :: more, current =>
    thenIterator (skip δ r current entry.holes) fun beforeElement =>
      thenIterator (element δ r strict env beforeElement entry.element)
        (entries δ r strict env trailing rest more)

theorem run_elements (items : List PatternEntry) (trailing : Nat) (rest : Option PatternTarget)
    (it : IteratorRecord) :
    run δ (Destructuring.iteratorElements r strict env it items trailing rest) =
      entries δ r strict env trailing rest items it := by
  induction items generalizing it with
  | nil =>
    simp only [Destructuring.iteratorElements,List.forIn_nil,pure,Bind.bind,entries,thenIterator]
    simp only [run_bind,run_done,followed_success,run_elision]
    congr 1
    funext pair
    rcases pair with ⟨last,err|_⟩
    · exact run_done _
    · cases rest
      · exact run_done _
      · exact run_restElement _ _
  | cons x xs ih =>
    simp only [Destructuring.iteratorElements,List.forIn_cons,Bind.bind,Program.bind_assoc,
      entries,thenIterator]
    rw [run_bind,run_elision]
    congr 1
    funext pair
    rcases pair with ⟨beforeElement,err|_⟩
    · exact run_done _
    · simp only [Program.bind_assoc]
      rw [run_bind,run_element]
      congr 1
      funext pair
      rcases pair with ⟨afterElement,err|_⟩
      · exact run_done _
      · exact ih afterElement

/-- Both BindingPattern : ArrayBindingPattern and all five array
assignment cases, including an empty pattern and trailing elisions.
GetIterator failure bypasses close. Otherwise the record delivered with
the completion selects whether IteratorClose is performed. -/
def arrayEffect (δ : Dispatch) (r : Realm) (strict : Bool) (env : Option EnvId)
    (items : List PatternEntry) (trailing : Nat) (rest : Option PatternTarget)
    (source : Value) : Effect Unit :=
  followed (sync δ r source) fun initial =>
    followed (entries δ r strict env trailing rest items initial) (finish δ)

theorem run_array_pattern (items : List PatternEntry) (trailing : Nat)
    (rest : Option PatternTarget) (source : Value) :
    run δ (Destructuring.arrayPattern r strict items trailing rest source env) =
      arrayEffect δ r strict env items trailing rest source := by
  simp only [Destructuring.arrayPattern,arrayEffect,Bind.bind,run_bind,run_sync,
    run_elements,run_finish]

/-- Intermediates report all abrupt completions inside the iterator
reply. No command failure bypasses the finish decision. -/
def Reports (p : Effect α) : Prop :=
  ∀ {h final err}, ¬ p h final (.error err)

theorem Reports.seq {p : Effect α} {q : α → Effect β}
    (hp : Reports p) (hq : ∀ x, Reports (q x)) : Reports (followed p q) := by
  intro _ _ _ bad
  rcases followed_error.mp bad with e|⟨_,x,_,e⟩
  · exact hp e
  · exact hq x e

theorem Reports.captured {p : Effect α} {q : Outcome α → Effect β}
    (hq : ∀ x, Reports (q x)) : Reports (inspect p q) := by
  rintro _ _ _ ⟨_,x,_,e⟩
  exact hq x e

theorem Reports.success (x : α) : Reports (ReferenceRecords.success x) := by
  rintro _ _ _ ⟨_,bad⟩; cases bad

theorem Reports.thenIterator {p : Effect Result} {q : IteratorRecord → Effect Result}
    (hp : Reports p) (hq : ∀ it, Reports (q it)) :
    Reports (DestructuringAudit.thenIterator p q) := by
  refine hp.seq ?_
  rintro ⟨it,err|_⟩
  · exact Reports.success _
  · exact hq it

theorem skip_reports (n : Nat) : Reports (skip δ r it n) := by
  induction n with
  | zero => exact Reports.success _
  | succ n ih =>
    rw [skip]
    split
    · exact Reports.success _
    · apply Reports.captured
      rintro (err|(_|_))
      · exact Reports.success _
      · exact Reports.success _
      · exact ih

theorem read_reports : Reports (readValue δ r it) := by
  unfold readValue
  split
  · exact Reports.success _
  · apply Reports.captured
    rintro (err|(_|_)) <;> exact Reports.success _

theorem element_reports (e : PatternElement) : Reports (element δ r strict env it e) := by
  apply Reports.captured
  rintro (err|lhs)
  · exact Reports.success _
  · apply Reports.seq read_reports
    rintro ⟨_,err|_⟩
    · exact Reports.success _
    · exact Reports.captured fun _ => Reports.success _

theorem rest_reports (t : PatternTarget) : Reports (restElement δ r strict env it t) := by
  apply Reports.captured
  rintro (err|lhs)
  · exact Reports.success _
  · apply Reports.seq
    · rintro _ _ _ ⟨_,_,_,bad⟩; cases bad
    intro arr
    apply Reports.seq
    · intro _ _ _ bad
      rcases bad.reply with ⟨_,eq|eq⟩|eq <;> cases eq
    rintro ⟨_,err|_⟩
    · exact Reports.success _
    · exact Reports.captured fun _ => Reports.success _

theorem entries_report (items : List PatternEntry) (trailing : Nat) (rest : Option PatternTarget) :
    Reports (entries δ r strict env trailing rest items it) := by
  induction items generalizing it with
  | nil =>
    apply Reports.thenIterator (skip_reports _)
    intro current
    cases rest
    · exact Reports.success _
    · exact rest_reports _
  | cons x xs ih =>
    exact Reports.thenIterator (skip_reports _) fun _ =>
      Reports.thenIterator (element_reports _) fun _ => ih

theorem array_iff (items : List PatternEntry) (trailing : Nat)
    (rest : Option PatternTarget) (source : Value) :
    Runs δ h (Destructuring.arrayPattern r strict items trailing rest source env) final out ↔
      (∃ err, sync δ r source h final (.error err) ∧ out = .error err) ∨
      ∃ acquired initial processed answer, sync δ r source h acquired (.ok initial) ∧
        entries δ r strict env trailing rest items initial acquired processed (.ok answer) ∧
        finish δ answer processed final out := by
  change run δ _ _ _ _ ↔ _
  rw [run_array_pattern,arrayEffect]
  constructor
  · rintro (⟨_,_,first,(⟨_,_,mid,last⟩|⟨_,bad,_⟩)⟩|bad)
    · exact .inr ⟨_,_,_,_,first,mid,last⟩
    · exact (entries_report _ _ _ bad).elim
    · exact .inl bad
  · rintro (bad|⟨_,_,_,_,first,mid,last⟩)
    · exact .inr bad
    · exact .inl ⟨_,_,first,.inl ⟨_,_,mid,last⟩⟩

theorem sync_open (source : Value) (got : sync δ r source h final (.ok it)) : it.done = false := ArgumentAudit.sync_done_false source got

/-- ArrayAssignmentPattern : [ ] closes its newly acquired iterator
without invoking next. Even a pending normal completion can be replaced
by lookup, call, or return-result validation failure. -/
theorem empty_close (source : Value) :
    Runs δ h (Destructuring.arrayPattern r strict [] 0 none source env) final out ↔
      (∃ err, sync δ r source h final (.error err) ∧ out = .error err) ∨
      ∃ mid it inner, sync δ r source h mid (.ok it) ∧ cleanup δ it mid final inner ∧
        out = IteratorRecord.closeDecision (.ok ()) inner := by
  rw [array_iff]
  apply or_congr Iff.rfl
  simp only [entries,thenIterator,skip,followed_success,success,Except.ok.injEq]
  constructor
  · rintro ⟨_,_,_,_,got,⟨rfl,rfl⟩,last⟩
    simp only [finish,sync_open _ got,Bool.false_eq_true,ite_false] at last
    exact ⟨_,_,_,got,last.choose_spec⟩
  · rintro ⟨_,_,_,got,done⟩
    refine ⟨_,_,_,_,got,⟨rfl,rfl⟩,?_⟩
    simp only [finish,sync_open _ got,Bool.false_eq_true,ite_false]
    exact ⟨_,done⟩

end Ecma262.Runtime.DestructuringAudit
