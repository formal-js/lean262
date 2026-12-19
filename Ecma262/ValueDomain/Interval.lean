module

public import Ecma262.ValueDomain.Language

@[expose] public section

namespace Ecma262.ValueDomain.Interval

inductive Bound where
  | inclusive
  | exclusive

/-- A homogeneous interval. A domain predicate makes the Number
exception for NaN apply even when an endpoint is also NaN. -/
structure Order (α : Type) where
  allowed : α → Prop
  lt : α → α → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x y, allowed x → allowed y → lt x y ∨ x = y ∨ lt y x

def real : Order Real :=
  ⟨fun _ => True,(· < ·),Real.lt_irrefl,Real.lt_trans,fun x y _ _ => Real.trichotomy x y⟩

def extendedReal : Order ExtendedReal :=
  ⟨fun _ => True,(· < ·),ExtendedReal.lt_irrefl,ExtendedReal.lt_trans,
    fun x y _ _ => ExtendedReal.trichotomy x y⟩

def bigint : Order Int :=
  ⟨fun _ => True,(· < ·),Int.lt_irrefl,Int.lt_trans,fun _ _ _ _ => by omega⟩

def numberLT (x y : Number) : Prop :=
  x.lessThan y = some true ∨ (x = .negZero ∧ y = .zero)

theorem numberLT_irrefl (x : Number) : ¬ numberLT x x := by
  rintro (lt|⟨rfl,e⟩)
  · obtain ⟨a,b,h,g,l⟩ := (number_lt_iff ..).mp lt
    cases Option.some.inj (h.symm.trans g)
    exact ExtendedReal.lt_irrefl _ l
  contradiction

theorem numberLT_trans {x y z : Number} (p : numberLT x y) (q : numberLT y z) :
    numberLT x z := by
  have zero : extended (.number .zero) = extended (.number .negZero) := rfl
  rcases p with lt|⟨rfl,rfl⟩ <;> rcases q with gt|⟨e,rfl⟩
  · obtain ⟨a,b,f,g,l⟩ := (number_lt_iff ..).mp lt
    obtain ⟨d,c,h,i,m⟩ := (number_lt_iff ..).mp gt
    cases Option.some.inj (g.symm.trans h)
    exact .inl ((number_lt_iff ..).mpr ⟨a,c,f,i,ExtendedReal.lt_trans l m⟩)
  · subst y
    obtain ⟨a,b,f,g,l⟩ := (number_lt_iff ..).mp lt
    exact .inl ((number_lt_iff ..).mpr ⟨a,b,f,zero.trans g,l⟩)
  · obtain ⟨a,b,f,g,l⟩ := (number_lt_iff ..).mp gt
    exact .inl ((number_lt_iff ..).mpr ⟨a,b,zero.symm.trans f,g,l⟩)
  contradiction

theorem numberLT_total (x y : Number) (hx : x ≠ .nan) (hy : y ≠ .nan) :
    numberLT x y ∨ x = y ∨ numberLT y x := by
  have finiteOrInf (n : Number) (h : n ≠ .nan) :
      ∃ r, extended (.number n) = some r := by
    cases n <;> simp_all [extended]
  obtain ⟨a,f⟩ := finiteOrInf x hx
  obtain ⟨b,g⟩ := finiteOrInf y hy
  rcases ExtendedReal.trichotomy a b with l|rfl|l
  · exact .inl (.inl ((number_lt_iff ..).mpr ⟨a,b,f,g,l⟩))
  · have h := (sameValueZero_iff x y).mpr (f.trans g.symm)
    have hz : Value.sameValueZero (.number x) (.number y) = true := by
      simpa [Number.sameValueZero,Number.sameValue,Value.sameValueZero,Value.sameValue,
        Value.canonicalizeKeyedCollectionKey] using h
    rw [sameValueZero] at hz
    simp only [signedZero,Value.number.injEq] at hz
    rcases hz with e|⟨rfl|rfl,rfl|rfl⟩
    · exact .inr (.inl e)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · exact .inl (.inr ⟨rfl,rfl⟩)
    exact .inr (.inl rfl)
  exact .inr (.inr (.inl ((number_lt_iff ..).mpr ⟨b,a,g,f,l⟩)))

def number : Order Number :=
  ⟨(· ≠ .nan),numberLT,numberLT_irrefl,numberLT_trans,numberLT_total⟩

def Order.bound (o : Order α) (b : Bound) (x y : α) : Prop :=
  o.lt x y ∨ (b = .inclusive ∧ x = y)

def Order.contains (o : Order α) (a : α) (left : Bound) (b : α) (right : Bound) (x : α) : Prop :=
  o.allowed x ∧ o.bound left a x ∧ o.bound right x b

theorem nan_excluded (a b : Number) (left right : Bound) :
    ¬ number.contains a left b right .nan := fun h => h.1 rfl

theorem zeros_ordered : number.lt .negZero .zero ∧ ¬ number.lt .zero .negZero := by
  have pos : number.lt .negZero .zero := .inr ⟨rfl,rfl⟩
  exact ⟨pos,fun h => number.irrefl _ (number.trans pos h)⟩

theorem zero_lower : number.contains .zero .inclusive (.inf false) .inclusive .zero ∧
    ¬ number.contains .zero .inclusive (.inf false) .inclusive .negZero := by
  refine ⟨⟨by intro h; contradiction,.inr ⟨rfl,rfl⟩,.inl (.inl rfl)⟩,?_⟩
  rintro ⟨_,h|⟨_,e⟩,_⟩
  · exact zeros_ordered.2 h
  contradiction

theorem Order.reversed (o : Order α) (a b : α) (l r : Bound) (rev : o.lt b a) (x : α) :
    ¬ o.contains a l b r x := by
  rintro ⟨_,p|⟨_,rfl⟩,q|⟨_,rfl⟩⟩
  · exact o.irrefl _ (o.trans (o.trans p q) rev)
  · exact o.irrefl _ (o.trans p rev)
  · exact o.irrefl _ (o.trans q rev)
  · exact o.irrefl _ rev

theorem Order.singleton (o : Order α) (a x : α) : o.contains a .inclusive a .inclusive x ↔
    o.allowed x ∧ x = a := by
  constructor
  · rintro ⟨h,p|⟨_,rfl⟩,q⟩
    · rcases q with lt|⟨_,e⟩
      · exact False.elim (o.irrefl _ (o.trans p lt))
      exact ⟨h,e⟩
    exact ⟨h,rfl⟩
  rintro ⟨h,rfl⟩; exact ⟨h,.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩

end Ecma262.ValueDomain.Interval
