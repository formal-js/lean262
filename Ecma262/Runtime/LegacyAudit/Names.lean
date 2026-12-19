module

public import Ecma262.Grammar.StatementErrors
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LegacyAudit
open Grammar Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Pass (x : Except ε α) := ∃ a, x = .ok a

theorem pass_bind {p : Except ε α} {k : α → Except ε β} :
    Pass (p >>= k) ↔ ∃ x, p = .ok x ∧ Pass (k x) := by
  cases p <;> simp [Pass,Bind.bind,Except.bind]

theorem pass_map {xs : List α} {f : α → Except ε β} :
    Pass (xs.mapM f) ↔ ∀ x ∈ xs, Pass (f x) := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => ⟨_,rfl⟩⟩
  | cons x xs ih =>
    simp only [List.mapM_cons,pass_bind,List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨v,h,w,e,_⟩; exact ⟨⟨v,h⟩,⟨w,e⟩⟩
    · rintro ⟨⟨v,h⟩,⟨w,e⟩⟩; exact ⟨v,h,w,e,_,rfl⟩

variable {x n : Node} {names : List JSString}

private theorem single (tag : n.symbol = some .BindingIdentifier)
    (ok : boundNames n = .ok names) : ∃ id, names = [id] := by
  cases n with
  | terminal => contradiction
  | token => contradiction
  | production nt ts ρ xs =>
    cases tag
    change identifierNames _ = _ at ok
    unfold identifierNames at ok
    split at ok
    · rename_i _ _ tok _
      cases hx : ModuleNames.identifier tok <;> simp [Bind.bind,Except.bind,pure,Except.pure,hx] at ok
      subst names;exact ⟨_,rfl⟩
    · split at ok <;> first | contradiction | cases ok;exact ⟨_,rfl⟩
    · contradiction

theorem operand_mem {xs : List Node} {f : Node → α} {nt : NT} {v : α}
    (m : (nt,x,v) ∈ ((xs.zip (xs.map f)).filterMap fun (child,attr) =>
      child.symbol.map fun tag => (tag,child,attr))) :
    x.symbol = some nt ∧ v = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.filterMap_cons] at m
    cases h : y.symbol <;> simp only [h,Option.map_none,Option.map_some,List.mem_cons,Prod.mk.injEq] at m
    · exact ih m
    · rcases m with ⟨rfl,rfl,rfl⟩|m
      · exact ⟨h,rfl⟩
      exact ih m

/-- No grammar or length side condition is required. A successful
BoundNames query at an ordinary function declaration is a singleton. -/
theorem singleton (tag : n.symbol = some .FunctionDeclaration)
    (ok : boundNames n = .ok names) : ∃ id, names = [id] := by
  cases n with
  | terminal => contradiction
  | token => contradiction
  | production nt ts ρ xs =>
    cases tag
    let node := Node.production .FunctionDeclaration ts ρ xs
    change namedDeclaration node ρ (operands node (Node.foldChildren bindingStep xs))
      .FunctionBody = _ at ok
    rw [Supplemental.fold_children] at ok
    generalize e : operands node (xs.map (Node.fold bindingStep)) = args at ok
    unfold namedDeclaration at ok
    simp only [show (NT.FunctionBody == NT.ClassTail) = false from rfl,Bool.false_eq_true,ite_false] at ok
    split at ok
    · rename_i child value rest
      split at ok
      · have inside : (.BindingIdentifier,child,value) ∈
            operands node (xs.map (Node.fold bindingStep)) := by rw [e]; exact .head _
        obtain ⟨kind,eq⟩ := operand_mem (xs := xs) (f := Node.fold bindingStep) inside
        rw [eq] at ok; exact single kind ok
      · contradiction
    · split at ok <;> first | contradiction | cases ok;exact ⟨_,rfl⟩

end Ecma262.Runtime.LegacyAudit
