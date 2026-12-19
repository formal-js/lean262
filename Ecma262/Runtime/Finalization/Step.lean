module

public import Ecma262.Runtime.WeakProcessing
public import Ecma262.CollectionKeys.Methods
public import Ecma262.Runtime.JobSchedule

@[expose] public section

namespace Ecma262.Runtime.Finalization
open EnvironmentRecords (required_iff finish_iff)
open CollectionKeys.Methods (write_at)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h m f : Heap} {o : ObjectId} {browser : Bool}
    {c : Cell} {s : FinalizationSlots} {cb : JobCallback} {e : Abrupt}
    {x : Value} {i : Nat} {cell : FinalizationCell}

/-- A choice identifies an occurrence. Even equal records in the same
list are selected by different indices. -/
structure Pick (h : Heap) (o : ObjectId) (c : Cell) (s : FinalizationSlots)
    (i : Nat) (cell : FinalizationCell) : Prop where
  existsAt : h.objects o = some c
  registry : c.finalization = some s
  index : s.cells[i]? = some cell
  empty : cell.target = none

def removed (h : Heap) (o : ObjectId) (c : Cell) (s : FinalizationSlots) (i : Nat) : Heap :=
  h.set o {c with finalization := some {s with cells := s.cells.eraseIdx i}}

/-- The callback is fixed at entry, whereas the cells are read anew
after each normal callback completion. -/
def step (o : ObjectId) (browser : Bool) (cb : JobCallback) (_ : Unit) : Program (Unit ⊕ Unit) := do
  let c ← read o
  let slots ← required c.finalization
  let some i ← Program.issue (.chooseCleared slots.cells) | return .inr ()
  let cell ← required slots.cells[i]?
  let updated := {slots with cells := slots.cells.eraseIdx i}
  write o {c with finalization := some updated}
  let _ ← hostCallJobCallback browser cb .undefined [cell.held]
  return .inl ()

def Call (δ : Dispatch) (o : ObjectId) (browser : Bool) (cb : JobCallback)
    (h f : Heap) (out : Outcome Value) : Prop :=
  ∃ c s i cell, Pick h o c s i cell ∧
    Runs δ (removed h o c s i) (hostCallJobCallback browser cb .undefined [cell.held]) f out

def At (h : Heap) (o : ObjectId) := ∃ c s, h.objects o = some c ∧ c.finalization = some s

def Selection (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .chooseCleared cells, out =>
    f = h ∧ (out = .ok none ∨ ∃ i cell, cells[i]? = some cell ∧
      cell.target = none ∧ out = .ok (some i))
  | _, .cleanupError v, out => f = {h with cleanupErrors := h.cleanupErrors ++ [v]} ∧ out = .ok ()
  | _, _, _ => True

theorem selection {cmd : Command α} {out} (exec : Executes δ h cmd f out) :
    Selection h f cmd out := by
  cases exec <;> try exact True.intro
  case stopCleanup => exact ⟨rfl,.inl rfl⟩
  case chooseCleared index empty => exact ⟨rfl,.inr ⟨_,_,index,empty,rfl⟩⟩
  case cleanupError => exact ⟨rfl,rfl⟩

theorem choices {cells : List FinalizationCell} {k : Option Nat → Program α} :
    Runs δ h (Program.bind (Program.issue (.chooseCleared cells)) k) f out ↔
      Runs δ h (k none) f out ∨
      ∃ i cell, cells[i]? = some cell ∧ cell.target = none ∧ Runs δ h (k (some i)) f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨rfl,rfl|⟨i,v,atIndex,cleared,rfl⟩⟩ := selection cmd
      · exact .inl rest
      · exact .inr ⟨i,v,atIndex,cleared,rest⟩
  · rintro (done|⟨i,v,atIndex,cleared,rest⟩)
    · exact .step .stopCleanup done
    · exact .step (.chooseCleared atIndex cleared) rest

theorem read_cell {k : Cell → Program α} :
    Runs δ h (Program.bind (read o) k) f out ↔
      ∃ c, h.objects o = some c ∧ Runs δ h (k c) f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨c,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      exact ⟨c,found,rest⟩
  · rintro ⟨c,found,run⟩; exact .step (.read found) run

theorem observe_step :
    Runs δ h (step o browser cb ()) f out ↔
      (At h o ∧ f = h ∧ out = .ok (.inr ())) ∨
      (∃ v, Call δ o browser cb h f (.ok v) ∧ out = .ok (.inl ())) ∨
      (∃ err, Call δ o browser cb h f (.error err) ∧ out = .error err) := by
  simp only [step,Bind.bind,read_cell,required_iff,choices]
  constructor
  · rintro ⟨c,live,s,slot,done|⟨i,v,index,cleared,next⟩⟩
    · exact .inl ⟨⟨c,s,live,slot⟩,finish_iff.mp done⟩
    · obtain ⟨actual,eq,next⟩ := next
      cases Option.some.inj (index.symm.trans eq)
      rw [write_at live,Conventions.question_iff] at next
      rcases next with ⟨_,x,go,last⟩|⟨e,go,rfl⟩
      · cases last
        exact .inr (.inl ⟨x,⟨c,s,i,v,⟨live,slot,index,cleared⟩,go⟩,rfl⟩)
      · exact .inr (.inr ⟨e,⟨c,s,i,v,⟨live,slot,index,cleared⟩,go⟩,rfl⟩)
  · rintro (⟨⟨c,s,live,slot⟩,rfl,rfl⟩|⟨x,⟨c,s,i,v,pick,go⟩,rfl⟩|⟨e,⟨c,s,i,v,pick,go⟩,rfl⟩)
    · exact ⟨_,live,_,slot,.inl .done⟩
    all_goals
      refine ⟨_,pick.existsAt,_,pick.registry,.inr ⟨i,v,pick.index,pick.empty,?_⟩⟩
      refine ⟨_,pick.index,?_⟩
      rw [write_at pick.existsAt]
    · exact Runs.bind_normal go .done
    · exact Runs.bind_abrupt go

end Ecma262.Runtime.Finalization
