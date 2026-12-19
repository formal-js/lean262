module

public import Ecma262.Grammar.ClassEarlyAuditBindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ClassEarlyAudit
open Classes
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {body tail x : Node}

def ctor (x : Node) := classElementKind x == .constructorMethod

/-- Every selected constructor contributes a distinct *position* to
PrototypePropertyNameList. Neither static "constructor" methods nor
computed keys are counted. This direction needs no String-valued
rendering witness for the other (possibly oversized) literal keys. -/
theorem ctor_key (h : ctor x = true) :
    isStatic x = false ∧ named x constructorName = true ∧
    ∃ ts ρ xs, x.children = [.production .MethodDefinition ts ρ xs] := by
  unfold ctor classElementKind at h
  split at h
  · contradiction
  · rename_i ts ρ xs eq
    split at h
    · exact ⟨by rw [isStatic,eq],‹_›,ts,ρ,xs,eq⟩
    · contradiction
  · contradiction

private theorem le_keys (xs : List Node) :
    (xs.filter ctor).length ≤
      (xs.filterMap (fun x => if isStatic x then none else propertyName x)).countP
        (hasText · constructorName) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons,List.filterMap_cons]
    by_cases yes : ctor x = true
    · obtain ⟨no,name,_⟩ := ctor_key yes
      obtain ⟨key,found,ok⟩ := (Option.any_eq_true _ _).mp name
      simp only [yes,ite_true,no,Bool.false_eq_true,ite_false,found,List.length_cons,
        List.countP_cons,ok,Nat.add_le_add_iff_right]
      exact ih
    · rw [ite_eq_right yes]
      split
      · exact ih
      · rw [List.countP_cons]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem at_most_one (ok : validClassBody body = true) :
    ((classElements body).filter ctor).length ≤ 1 :=
  Nat.le_trans (le_keys _) (of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)

private theorem find_eq (xs : List Node) : xs.find? ctor = (xs.filter ctor).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.filter_cons]
    cases ctor x <;> first | rfl | exact ih

theorem selected (ok : validClassBody body = true) :
    constructorMethod body = some x ↔
      x ∈ classElements body ∧ classElementKind x = .constructorMethod := by
  constructor
  · intro found
    exact ⟨List.mem_of_find?_eq_some found,beq_iff_eq.mp (List.find?_some (p := ctor) found)⟩
  · rintro ⟨mem,kind⟩
    have present : x ∈ (classElements body).filter ctor :=
      List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr kind⟩
    have bound := at_most_one ok
    change (classElements body).find? ctor = _
    rw [find_eq]
    generalize (classElements body).filter ctor = xs at *
    rcases xs with _|⟨y,_|⟨z,rest⟩⟩
    · contradiction
    · rw [List.mem_singleton.mp present]; rfl
    · simp at bound

/-- The draft performs a single ConstructorMethod search. The preceding
uniqueness check makes this equivalent to a restriction on *every*
constructor nested directly in the body, including its parameters. -/
theorem tail_iff (found : child tail .ClassBody = some body) :
    validClassTail tail = true ↔
      validClassBody body = true ∧
      (child tail .ClassHeritage = none →
        ∀ x ∈ classElements body, classElementKind x = .constructorMethod →
          classHasDirectSuper x = false) := by
  rw [validClassTail,found,Bool.and_eq_true]
  apply and_congr_right
  intro ok
  cases child tail .ClassHeritage with
  | some => simp
  | none =>
    simp only [Option.isSome_none,Bool.false_or,Bool.not_eq_true',Option.any_eq_false,
      forall_const]
    simp only [selected ok,and_imp]

theorem constructor_restrictions (valid : validClassTail tail = true)
    (found : child tail .ClassBody = some body) (mem : x ∈ classElements body)
    (kind : classElementKind x = .constructorMethod) :
    isStatic x = false ∧
    (∃ method, child x .MethodDefinition = some method ∧ specialMethod method = false) ∧
    (classHasDirectSuper x = true → (child tail .ClassHeritage).isSome = true) := by
  obtain ⟨ok,base⟩ := (tail_iff found).mp valid
  obtain ⟨static,name,ts,ρ,xs,shape⟩ := ctor_key (x := x) (beq_iff_eq.mpr kind)
  have elem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem
  refine ⟨static,⟨.production .MethodDefinition ts ρ xs,?_,?_⟩,?_⟩
  · rw [child,shape]; rfl
  · have meth : child x .MethodDefinition = some (.production .MethodDefinition ts ρ xs) :=
      by rw [child,shape]; rfl
    have noblock : child x .ClassStaticBlock = none := by rw [child,shape]; rfl
    simp only [validClassElement,noblock,static,meth,name,Bool.false_and,Bool.not_false,
      Bool.true_and,Bool.false_eq_true,ite_false,ite_true] at elem
    split at elem
    · split at elem
      · split at elem
        · contradiction
        · exact (Bool.not_eq_true' _).mp elem
      · contradiction
    · exact (Bool.not_eq_true' _).mp elem
  · intro call
    cases eq : child tail .ClassHeritage with
    | none => rw [base eq _ mem kind] at call; contradiction
    | some => rfl

end Ecma262.Grammar.ClassEarlyAudit
