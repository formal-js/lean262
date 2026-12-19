module

public import Ecma262.Runtime.EnumerationAudit.Safety
public import Ecma262.Runtime.Invariants.Ordinary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

/-- Two heaps which differ only in the private cursor of one iterator.
All other slots, objects, enumeration guards and contexts coincide. -/
def cursorHeap (m : Heap) (id : ObjectId) (c : Cell) (s : ForInIterator) : Heap :=
  {m with objects := fun j => if j = id then some {c with forInIterator := some s} else m.objects j}

def Holds (m : Heap) (id : ObjectId) (s : ForInIterator) (h : Heap) : Prop :=
  ∃ c, m.objects id = some c ∧ h = cursorHeap m id c s

variable {m h final : Heap} {id obj : ObjectId} {c : Cell} {s : ForInIterator}
    {δ : Dispatch}

theorem Holds.start (live : h.objects id = some c) (found : c.forInIterator = some s) :
    Holds h id s h := by
  refine ⟨c,live,?_⟩
  unfold cursorHeap
  have objects : (fun j => if j = id then some {c with forInIterator := some s} else h.objects j)
      = h.objects := by
    funext j
    by_cases here : j = id
    · subst j; simp [live,← found]
    · simp [here]
  rw [objects]

theorem Holds.slot (holds : Holds m id s h) :
    ∃ c, h.objects id = some c ∧ c.forInIterator = some s := by
  obtain ⟨c,_,rfl⟩ := holds
  exact ⟨{c with forInIterator := some s},by simp [cursorHeap],rfl⟩

theorem Holds.other (holds : Holds m id s h) (ne : obj ≠ id) :
    h.objects obj = m.objects obj := by
  obtain ⟨_,_,rfl⟩ := holds
  simp [cursorHeap,ne]

theorem set_cursor (found : h.objects id = some c) (next : ForInIterator) :
    h.set id {c with forInIterator := some next} = cursorHeap h id c next := by
  have keep : (fun j =>
      if j = id && ((h.objects j).bind Cell.buffer).any (fun b => !b.detached) &&
          !(c.buffer.any (fun b => !b.detached)) then h.detachments j + 1 else h.detachments j)
      = h.detachments := by
    funext j
    by_cases here : j = id
    · subst j
      simp [found]
    · simp [here]
  have guards : Heap.writeGuards id (some c) c.base h.guards = h.guards :=
    Heap.writeGuards_unchanged id c c.base h.guards (fun g => Ecma262.Runtime.Enumeration.Guard.write_self g id c.base)
  simp only [Heap.set,cursorHeap,found,keep,guards]

theorem Holds.written (holds : Holds m id s h) (found : h.objects id = some c) (next : ForInIterator) :
    Holds m id next (h.set id {c with forInIterator := some next}) := by
  rw [set_cursor found]
  obtain ⟨cell,live,rfl⟩ := holds
  simp only [cursorHeap,ite_true,Option.some.injEq] at found
  subst c
  refine ⟨_,live,?_⟩
  unfold cursorHeap
  congr 1
  funext j
  by_cases here : j = id <;> simp [here]

theorem Holds.write_step {next : ForInIterator} (holds : Holds m id s h)
    (step : Runs δ h (writeForIn id next) final out) :
    Holds m id next final ∧ out = .ok () := by
  obtain ⟨c,found,_⟩ := holds.slot
  simp only [writeForIn,Bind.bind,read_at found] at step
  change ReferenceRecords.run δ _ _ _ _ at step
  rw [ReferenceRecords.run_write] at step
  obtain ⟨_,rfl,rfl⟩ := step
  exact ⟨holds.written found next,rfl⟩

/-- Exactly the three user-visible internal methods used by enumeration.
Key lists must satisfy the internal-method invariant forbidding duplicates. -/
inductive Query : Type → Type
  | snapshot : Query (List Key)
  | descriptor (name : JSString) : Query (Option Property)
  | parent : Query (Option ObjectId)

def Query.method : Query α → Method α
  | .snapshot => .ownKeys
  | .descriptor k => .own (.str k)
  | .parent => .getProto

def Query.valid : Query α → Outcome α → Prop
  | .snapshot, .ok keys => keys.Nodup
  | _, _ => True

/-- The iterator is inaccessible to ECMAScript code. Calling the three
internal methods must not reveal a private cursor change. This condition
still permits arbitrary user-visible effects and abrupt completions. -/
def PrivateCalls (δ : Dispatch) (id : ObjectId) : Prop :=
  ∀ {α : Type} (q : Query α) {m h final s obj out},
    Holds m id s h → Runs δ h (invoke obj q.method) final out →
      ∃ after, Runs δ m (invoke obj q.method) after out ∧ Holds after id s final ∧ q.valid out

def Query.value (b : Ordinary) : Query α → α
  | .snapshot => b.ownPropertyKeys
  | .descriptor name => b.own (.str name)
  | .parent => b.prototype

theorem Query.valid_value (q : Query α) (b : Ordinary) : q.valid (.ok (q.value b)) := by
  cases q <;> first | exact True.intro | exact Invariants.ordinaryKeysUnique _

private def plain : Flavor → Bool
  | .ordinary | .bound .. => true
  | _ => false

private theorem basic_read (q : Query α) (stack : ContextStack) (obj : ObjectId) (cell : Cell) :
    basic.body stack obj cell q.method =
      if plain cell.flavor then some (.done (q.value cell.base)) else none := by
  simp only [basic]
  cases q <;> cases cell.flavor <;> rfl

theorem basic_private (id : ObjectId) : PrivateCalls basic id := by
  intro α q m h final s obj out holds run
  obtain ⟨cell,p,found,method,response⟩ := Conventions.method_iff.mp run
  rw [basic_read] at method
  split at method
  · rename_i ordinary
    cases method; cases response
    refine ⟨m,?_,holds,q.valid_value _⟩
    by_cases here : obj = id
    · subst obj
      obtain ⟨old,live,rfl⟩ := holds
      simp only [cursorHeap,ite_true,Option.some.injEq] at found
      subst cell
      exact Conventions.method_iff.mpr ⟨old,_,live,
        by rw [basic_read,show plain old.flavor = true from ordinary]; rfl,.done⟩
    · rw [holds.other here] at found
      exact Conventions.method_iff.mpr ⟨cell,_,found,by rw [basic_read,ordinary]; rfl,.done⟩
  · contradiction

end Ecma262.Runtime.Enumeration.Immediate
