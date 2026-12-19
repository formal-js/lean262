module

public import Ecma262.Runtime.Invariants.Observations

@[expose] public section

namespace Ecma262.Runtime.Invariants

/-- The ordinary-object restrictions apply to the slots themselves,
independently of whether an ECMAScript caller has observed them yet. -/
structure Preserves (a b : Ordinary) : Prop where
  closed : a.extensible = false →
    b.extensible = false ∧ b.prototype = a.prototype ∧
      ∀ k, a.own k = none → b.own k = none
  retained : ∀ k p, a.own k = some p → p.configurable = false →
    ∃ q, b.own k = some q ∧ Descriptor.allowed p q = true

theorem allowed_self (p : Property) : Descriptor.allowed p p = true := by
  obtain ⟨f,e,c⟩ := p
  cases f with
  | data v w => cases w <;> cases c <;> simp [Descriptor.allowed,Value.sameValue]
  | accessor g s => cases c <;> simp [Descriptor.allowed]

theorem Preserves.refl (a : Ordinary) : Preserves a a :=
  ⟨fun h => ⟨h,rfl,fun _ v => v⟩, fun _ p old _ => ⟨p,old,allowed_self p⟩⟩

theorem preserves_prevent (a : Ordinary) : Preserves a a.preventExtensions :=
  ⟨fun _ => ⟨rfl,rfl,fun _ v => v⟩,fun _ p old _ => ⟨p,old,allowed_self p⟩⟩

theorem preserves_proto (a : Ordinary) (p : Option ObjectId)
    (change : a.extensible = true ∨ p = a.prototype) :
    Preserves a {a with prototype := p} := by
  refine ⟨fun closed => ⟨closed,?_,fun _ v => v⟩,fun _ q old _ => ⟨q,old,allowed_self q⟩⟩
  exact change.resolve_left (by simp [closed])

theorem preserves_define (a : Ordinary) (k : Key) (d : Descriptor) :
    Preserves a (a.defineOwnProperty k d).2 := by
  unfold Ordinary.defineOwnProperty
  split
  · exact .refl _
  next q valid =>
    constructor
    · intro closed
      refine ⟨closed,rfl,?_⟩
      intro j absent
      by_cases eq : j = k
      · subst j
        simp [Descriptor.validate,closed,absent] at valid
      · simp [Ordinary.put,eq,absent]
    · intro j p old _
      by_cases eq : j = k
      · subst j
        rw [old] at valid
        exact ⟨q,by simp [Ordinary.put],Descriptor.accepted _ _ _ _ valid⟩
      exact ⟨p,by simp [Ordinary.put,eq,old],allowed_self p⟩

theorem preserves_delete (a : Ordinary) (k : Key) : Preserves a (a.delete k).2 := by
  unfold Ordinary.delete
  split
  · exact .refl _
  next p found =>
    split
    · next yes =>
      constructor
      · intro closed
        refine ⟨closed,rfl,?_⟩
        intro j old
        simp [Ordinary.remove,old]
      · intro j q old locked
        have ne : j ≠ k := by
          intro h
          subst j
          rw [found] at old
          cases old
          simp [locked] at yes
        exact ⟨q,by simp [Ordinary.remove,ne,old],allowed_self q⟩
    · exact .refl _

/-- A non-configurable data property can lose writability only once.
Once frozen, SameValue is maintained through any number of updates. -/
theorem allowed_trans (p q t : Property) (a : Descriptor.allowed p q = true)
    (b : Descriptor.allowed q t = true) : Descriptor.allowed p t = true := by
  obtain ⟨u,i,x⟩ := p
  obtain ⟨v,j,y⟩ := q
  obtain ⟨w,k,z⟩ := t
  cases x
  · cases y <;> cases u <;> cases v <;> cases w <;>
      simp [Descriptor.allowed,Value.sameValue] at a b ⊢
    · rcases a with ⟨rfl,h⟩
      rcases b with ⟨⟨rfl,rfl⟩,e⟩
      rcases h with h | ⟨rfl,rfl⟩
      · simp [h]
      · exact ⟨⟨rfl,rfl⟩,.inr (by simpa using e)⟩
    · rcases a with ⟨rfl,rfl,rfl⟩
      simpa using b
  · rfl

theorem Preserves.trans {a b c : Ordinary} (ab : Preserves a b) (bc : Preserves b c) :
    Preserves a c := by
  constructor
  · intro closed
    obtain ⟨bClosed,p,q⟩ := ab.closed closed
    obtain ⟨cClosed,s,t⟩ := bc.closed bClosed
    exact ⟨cClosed,s.trans p,fun k h => t k (q k h)⟩
  · intro k p old locked
    obtain ⟨q,next,allowed⟩ := ab.retained k p old locked
    have lock : q.configurable = false := by
      simp [Descriptor.allowed,locked] at allowed
      exact allowed.1.1
    obtain ⟨t,last,allowed'⟩ := bc.retained k q next lock
    exact ⟨t,last,allowed_trans _ _ _ allowed allowed'⟩

namespace Keys

def numeric (xs : List Key) :=
  xs.filterMap fun k => (Ordinary.arrayIndex k).map fun i => (i,k)

def other (xs : List Key) :=
  xs.filter fun k => match k with | .str _ => (Ordinary.arrayIndex k).isNone | _ => false

def symbols (xs : List Key) :=
  xs.filter fun k => match k with | .sym _ => true | _ => false

theorem partition (xs : List Key) :
    ((numeric xs).map Prod.snd ++ other xs ++ symbols xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    cases x with
    | sym id =>
      change ((numeric xs).map Prod.snd ++ other xs ++ Key.sym id :: symbols xs).Perm _
      exact List.perm_middle.trans (ih.cons _)
    | str name =>
      cases h : Ordinary.arrayIndex (.str name) with
      | some i =>
        simp only [numeric,other,symbols,List.filterMap_cons,List.filter_cons,h,Option.map_some,
          Option.isNone_some,Bool.false_eq_true,↓reduceIte,List.map_cons,List.cons_append]
        exact ih.cons _
      | none =>
        simp only [numeric,other,symbols,List.filterMap_cons,List.filter_cons,h,Option.map_none,
          Option.isNone_none,Bool.false_eq_true,↓reduceIte]
        rw [List.append_assoc,List.cons_append]
        rw [List.append_assoc] at ih
        exact List.perm_middle.trans (ih.cons _)

end Keys

theorem ordinaryKeysPerm (a : Ordinary) : a.ownPropertyKeys.Perm a.order :=
  (((List.mergeSort_perm (Keys.numeric a.order)
    (fun x y => decide (x.1 ≤ y.1))).map Prod.snd).append_right
    (Keys.other a.order) |>.append_right (Keys.symbols a.order)).trans (Keys.partition a.order)

theorem ordinaryKeysUnique (a : Ordinary) : a.ownPropertyKeys.Nodup :=
  (ordinaryKeysPerm a).symm.nodup a.uniqueKeys

theorem ordinaryKeysDomain (a : Ordinary) (k : Key) :
    k ∈ a.ownPropertyKeys ↔ (a.own k).isSome = true :=
  (ordinaryKeysPerm a).mem_iff.trans (a.domain k)

end Ecma262.Runtime.Invariants
