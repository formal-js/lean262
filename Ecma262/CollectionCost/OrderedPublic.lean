module

public import Ecma262.CollectionCost.OrderedReserve
public import Ecma262.Runtime.ContainerIterators

@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Collections Ecma262.Runtime Ecma262.Runtime.ContainerIterators

variable {α : Type}

def observed (s : Ordered α) (q : Mode α) (cursor : Cursor) : Option Yield × Cursor :=
  let (entry,j) := s.next cursor
  (entry.map (fun (k,v) => q.item k v),j)

theorem observed_eq (s : Ordered α) (q : Mode α) (cursor : Cursor) :
    s.observed q cursor = q.observed s.view cursor := by
  unfold observed Mode.observed
  rw [next_eq]

def edit (s : Ordered α) : Edit α → Ordered α
  | .clear => s.clear
  | .delete k => (s.remove k).2
  | .insert k v => s.put k v

def answer (s : Ordered α) (o : ObjectId) : Edit α → Value
  | .clear => .undefined
  | .delete k => .boolean (s.remove k).1
  | .insert .. => .object o

theorem edit_eq (s : Ordered α) (cmd : Edit α) : (s.edit cmd).view = cmd.apply s.view := by
  cases cmd with
  | clear => exact s.clear_eq
  | delete k => exact congrArg Prod.snd (s.remove_eq k)
  | insert k v => exact s.put_eq k v

theorem answer_eq (s : Ordered α) (o : ObjectId) (cmd : Edit α) :
    s.answer o cmd = cmd.answer o s.view := by
  cases cmd with
  | clear | insert => rfl
  | delete k => exact congrArg Value.boolean (congrArg Prod.fst (s.remove_eq k))

variable {s : Ordered α} {q : Mode α} {h : Heap} {o g fn id pairId : ObjectId}
  {current : Cursor} {r caller owner : Realm} {c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- Observation via the sparse position tree, including the completed case
where no collection data slot must be consulted. The iterator can be used
again in the resulting heap, with any subsequent collection mutations. -/
theorem public_step (method : Installed h fn owner q.successor)
    (position : q.atCursor r h o g current) (contents : q.source h o s.view current)
    (free : h.objects id = none)
    (room : ∀ a b, (s.observed q current).1 = some (.array a b) →
      h.objects pairId = none ∧ id ≠ pairId) (args : List Value) :
    let item := s.observed q current
    ∃ f, Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object g) args)
      f (.ok (.object id)) ∧ q.atCursor r f o g item.2 ∧
      Mode.reported r owner f id pairId item.1 ∧ Unchanged h f g ∧
      f.contexts = h.contexts ∧ q.source f o s.view item.2 := by
  rw [observed_eq] at room ⊢
  obtain ⟨f,run,after,report,preserved,contexts⟩ :=
    Mode.public_step (caller := caller) (opts := opts) (host := host) (policy := policy)
      method position contents free room args
  refine ⟨f,run,after,report,preserved,contexts,?_⟩
  cases current with
  | finished => trivial
  | active i =>
    obtain ⟨cell,found,slot⟩ := contents
    have distinct : o ≠ g := (show q.Active r h o g i from position).distinct
    cases (q.observed s.view (.active i)).2 with
    | finished => trivial
    | active => exact ⟨cell,preserved _ _ distinct found,slot⟩

/-- A public edit leaves a suspended iterator at its existing absolute
position. A completed one stays completed, even through a later insert. -/
theorem public_edit (cmd : Edit α) (method : Installed h fn owner (q.applyCode cmd))
    (found : h.objects o = some c) (data : q.slot c = some s.view)
    (position : q.atCursor r h o g current) (distinct : o ≠ g) :
    let after := s.edit cmd
    let final := h.set o (q.writeData c after.view)
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) (q.arguments cmd))
      final (.ok (s.answer o cmd)) ∧ q.atCursor r final o g current ∧
      final.objects o = some (q.writeData c after.view) ∧ q.source final o after.view current := by
  intro after final
  have written : final.objects o = some (q.writeData c after.view) := by
    simp [final,Heap.set]
  refine ⟨?_,?_,written,?_⟩
  · unfold final after
    rw [answer_eq,edit_eq]
    exact Mode.edit cmd method found data
  · cases current with
    | finished => exact (show q.Finished r h g from position).mutate distinct _
    | active i => exact (show q.Active r h o g i from position).mutate _
  · cases current with
    | finished => trivial
    | active => exact ⟨_,written,q.readAfter _ _⟩

end Ecma262.CollectionCost.Ordered
