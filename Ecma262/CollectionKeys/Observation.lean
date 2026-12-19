module

public import Ecma262.CollectionKeys.Methods

@[expose] public section

namespace Ecma262.CollectionKeys
open Collections Ecma262.Runtime Methods

variable {α : Type} {xs ys : Entries α}
  {visible : Value → Prop} {k : Value}

/-- Agreement only on the queries presented to the weak collection.
The lists may have different lengths, insertion orders and holes. -/
def Agree (visible : Value → Prop) (xs ys : Entries α) :=
  ∀ k, visible k → lookup k xs = lookup k ys

theorem Agree.after (prior : Agree visible xs ys) (present : visible k)
    (left : Valid xs) (right : Valid ys) (reply : Reply α) :
    Agree visible (reply.entries xs k) (reply.entries ys k) := by
  intro l vl
  rw [Reply.lookup left,Reply.lookup right,prior k present,prior l vl]

theorem Weak.hidden {h : Heap} (valid : Weak h xs) (removed : WeakProcessing.Targets)
    (disjoint : ∀ u, visible u → u ∉ removed) :
    Agree visible xs (WeakProcessing.clearEntries removed xs) := by
  intro u mem
  rw [valid.lookup_sweep,ite_eq_right (disjoint _ mem)]

namespace Agree
variable {δ γ : Dispatch} {h g f t : Heap} {o : ObjectId} {c d : Cell}
  {left right : Outcome Value} {args : List Value}

/-- For WeakSet no operation can distinguish the presence or value
of any undisclosed key. The result holds across *different* heaps
and dispatchers, and the post-states again agree on the same queries. -/
theorem set {xs ys : SetData} (prior : Agree visible xs ys)
    (present : visible (argument args 0))
    (eligible : Identity.language h (argument args 0) = Identity.language g (argument args 0))
    (l : Weak h xs) (r : Weak g ys)
    (lc : h.objects o = some c) (rc : g.objects o = some d)
    (ls : c.weakSetData = some xs) (rs : d.weakSetData = some ys)
    (op : WeakSetMethod) (first : Runs δ h (weakSetMethod op (.object o) args) f left)
    (second : Runs γ g (weakSetMethod op (.object o) args) t right) :
    left = right ∧ ∃ c' d' xs' ys', f.objects o = some c' ∧ t.objects o = some d' ∧
      c'.weakSetData = some xs' ∧ d'.weakSetData = some ys' ∧
      Weak f xs' ∧ Weak t ys' ∧ Agree visible xs' ys' := by
  obtain ⟨c',cf,data,ok,answer⟩ := set_preserves l lc ls first
  obtain ⟨d',dt,data',ok',answer'⟩ := set_preserves r rc rs second
  have same : has xs (argument args 0) = has ys (argument args 0) :=
    congrArg Option.isSome (prior _ present)
  rw [same,eligible] at data ok answer
  exact ⟨answer.trans answer'.symm,c',d',_,_,cf,dt,data,data',ok,ok',
    prior.after present l.toValid r.toValid _⟩

/-- Ordinary WeakMap queries, including unconditionally rejected
computed requests. Accepted computed calls are split at the boundary
where user code can observe the rest of the heap. -/
theorem map {xs ys : MapData} (prior : Agree visible xs ys)
    (present : visible (argument args 0))
    (eligible : Identity.language h (argument args 0) = Identity.language g (argument args 0))
    (l : Weak h xs) (r : Weak g ys)
    (lc : h.objects o = some c) (rc : g.objects o = some d)
    (ls : c.weakMapData = some xs) (rs : d.weakMapData = some ys)
    (op : WeakMapMethod)
    (direct : op ≠ .getOrInsertComputed ∨ Identity.language h (argument args 0) = false)
    (first : Runs δ h (weakMapMethod op (.object o) args) f left)
    (second : Runs γ g (weakMapMethod op (.object o) args) t right) :
    left = right ∧ ∃ c' d' xs' ys', f.objects o = some c' ∧ t.objects o = some d' ∧
      c'.weakMapData = some xs' ∧ d'.weakMapData = some ys' ∧
      Weak f xs' ∧ Weak t ys' ∧ Agree visible xs' ys' := by
  have answer : ∃ reply, mapReply op (.object o) (argument args 1)
      (Identity.language h (argument args 0)) (lookup (argument args 0) xs) = some reply := by
    cases eq : Identity.language h (argument args 0)
    · cases op <;> exact ⟨_,rfl⟩
    · have diff := direct.resolve_right (by rw [eq]; simp)
      cases op <;> first | contradiction | exact ⟨_,rfl⟩
  obtain ⟨reply,found⟩ := answer
  obtain ⟨c',cf,data,ok,out⟩ := map_preserves l lc ls found first
  rw [eligible,prior _ present] at found
  obtain ⟨d',dt,data',ok',out'⟩ := map_preserves r rc rs found second
  exact ⟨out.trans out'.symm,c',d',_,_,cf,dt,data,data',ok,ok',
    prior.after present l.toValid r.toValid reply⟩

/-- The *program* reached in both heaps after validation of the weak
key is identical. It checks the caller's callback before returning a
hit or invoking the callback. Its execution can of course depend on
the callback's code and on further keys explicitly supplied there. -/
theorem computed {xs ys : MapData} (prior : Agree visible xs ys)
    (present : visible (argument args 0))
    (l : Identity.language h (argument args 0) = true)
    (r : Identity.language g (argument args 0) = true)
    (lc : h.objects o = some c) (rc : g.objects o = some d)
    (ls : c.weakMapData = some xs) (rs : d.weakMapData = some ys) :
    ∃ p : Program Value, ∀ (δ : Dispatch) (f : Heap) (out : Outcome Value),
      (Runs δ h (weakMapMethod .getOrInsertComputed (.object o) args) f out ↔ Runs δ h p f out) ∧
      (Runs δ g (weakMapMethod .getOrInsertComputed (.object o) args) f out ↔ Runs δ g p f out) := by
  refine ⟨do
    unless ← isCallable (argument args 1) do return ← .raise .typeError
    if let some value := lookup (argument args 0) ys then return value
    weakMapCompute o (argument args 0) (argument args 1),?_⟩
  intro dispatch final result
  rw [computed_iff lc ls args l,computed_iff rc rs args r]
  rw [prior _ present]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Agree
end Ecma262.CollectionKeys
