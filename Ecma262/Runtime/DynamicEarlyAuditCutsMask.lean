module

public import Ecma262.Runtime.DynamicEarlyAuditShapeOffsets

@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Cuts
open Grammar ASI

/-- Shapes of the insertion mask on a contiguous output interval.
An insertion at its very end is paired with the next emitted token
outside the interval or with end of input. -/
inductive Mask : Grammar.Stream → List Bool → Prop where
  | nil : Mask [] []
  | last : Mask [semi] [true]
  | copy : Mask ts bs → Mask (t :: ts) (false :: bs)
  | insert : Mask ts bs → Mask (semi :: t :: ts) (true :: false :: bs)

namespace Mask

theorem of_steps (steps : Steps c g args prev original out bits rs) : Mask out bits := by
  induction steps with
  | finish => exact .nil
  | eof => exact .last
  | copy _ _ ih => exact .copy ih
  | insert _ _ ih => exact .insert ih

theorem length (h : Mask ts bs) : bs.length = ts.length := by
  induction h <;> simp_all

theorem split {pre : Grammar.Stream} {pm : List Bool}
    (h : Mask (pre ++ ts) (pm ++ bits)) (len : pm.length = pre.length) :
    Mask pre pm ∧ Mask ts bits := by
  generalize e : pre ++ ts = whole at h
  generalize f : pm ++ bits = marks at h
  induction h generalizing pre pm with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp f
    exact ⟨.nil,.nil⟩
  | last =>
    cases pre with
    | nil => cases pm <;> cases len; cases e;cases f; exact ⟨.nil,.last⟩
    | cons =>
      cases pm with
      | nil => contradiction
      | cons =>
        obtain ⟨rfl,e'⟩ := List.cons.inj e
        obtain ⟨rfl,f'⟩ := List.cons.inj f
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e'
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp f'
        exact ⟨.last,.nil⟩
  | copy next ih =>
    cases pre with
    | nil => cases pm <;> cases len; cases e;cases f; exact ⟨.nil,.copy next⟩
    | cons =>
      cases pm with
      | nil => contradiction
      | cons =>
        obtain ⟨rfl,e'⟩ := List.cons.inj e
        obtain ⟨rfl,f'⟩ := List.cons.inj f
        obtain ⟨left,right⟩ := ih (Nat.succ.inj len) e' f'
        exact ⟨.copy left,right⟩
  | insert next ih =>
    cases pre with
    | nil => cases pm <;> cases len; cases e;cases f; exact ⟨.nil,.insert next⟩
    | cons a pre =>
      cases pm with
      | nil => contradiction
      | cons b pm =>
        obtain ⟨rfl,e'⟩ := List.cons.inj e
        obtain ⟨rfl,f'⟩ := List.cons.inj f
        have len' := Nat.succ.inj len
        cases pre with
        | nil => cases pm <;> cases len'; cases e';cases f'; exact ⟨.last,.copy next⟩
        | cons =>
          cases pm with
          | nil => contradiction
          | cons =>
            obtain ⟨rfl,e''⟩ := List.cons.inj e'
            obtain ⟨rfl,f''⟩ := List.cons.inj f'
            obtain ⟨left,right⟩ := ih (Nat.succ.inj len') e'' f''
            exact ⟨.insert left,right⟩

theorem tail (h : Mask (t :: ts) (false :: bits)) : Mask ts bits := by
  cases h
  assumption

end Mask

theorem masks {shape : RawShape c k out xs}
    (steps : Steps c g args prev original out marks rs)
    {pm bm : List Bool} (plen : pm.length = shape.params.length)
    (eq : marks = List.replicate (shape.before.flatMap Node.span).length false ++
      (pm ++ false :: false :: (bm ++ [false]))) :
    Mask shape.params pm ∧ Mask shape.body bm := by
  have ok := Mask.of_steps steps
  rw [shape.tokens,eq] at ok
  obtain ⟨_,rest⟩ := ok.split List.length_replicate
  obtain ⟨p,rest⟩ := rest.split plen
  have b := rest.tail.tail
  have same := b.length
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at same
  exact ⟨p,(b.split same).1⟩

end Ecma262.Runtime.DynamicEarlyAudit.Cuts
