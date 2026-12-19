module

public import Ecma262.Grammar.SourceCode
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ClassEarlyAudit
open Classes
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {tree : Node}

/-- The only private *use* productions. A private declaration is not a use. -/
def useSite : NT → Bool
  | .MemberExpression | .CallExpression | .OptionalChain | .RelationalExpression => true
  | _ => false

def uses (k : NT) (x : Node) : Bool :=
  useSite k && x.symbol == some .PrivateIdentifier

def locals (tree : Node) : List JSString :=
  if tree.symbol == some .ClassBody then privateBoundIdentifiers tree else []

/-- A free private reference has a path ending at a use site, with no
intervening ClassBody declaring this name. A failed StringValue (none)
cannot be bound, even by a malformed declaration. All bodies bind all
their private names at once, with no ordering condition on declarations. -/
inductive Free : Node → Option JSString → Prop where
  | direct {x : Node} {k : NT} {xs : List Node} {ts : Stream} {ρ : Env}
      (mem : x ∈ xs) (site : uses k x = true) :
      Free (.production k ts ρ xs) (identifierStringValue x)
  | nested {name : Option JSString} {x : Node} {k : NT} {xs : List Node} {ts : Stream} {ρ : Env}
      (mem : x ∈ xs) (pass : uses k x = false)
      (sub : Free x name)
      (unbound : ∀ s ∈ locals (.production k ts ρ xs), name ≠ some s) :
      Free (.production k ts ρ xs) name

def Bound (scope : List JSString) (name : Option JSString) : Prop :=
  ∃ s ∈ scope, name = some s

private theorem step (scope : List JSString) (ts : Stream) (ρ : Env) (xs : List Node) (k : NT) :
    allPrivateIdentifiersValid (.production k ts ρ xs) scope = true ↔
    ∀ x ∈ xs, if uses k x then Bound scope (identifierStringValue x)
      else allPrivateIdentifiersValid x (scope ++ locals (.production k ts ρ xs)) = true := by
  have plain (n : List JSString) :
      (xs.map allPrivateIdentifiersValid).all (· n) = true ↔
        ∀ x ∈ xs, allPrivateIdentifiersValid x n = true := by
    simp only [List.all_map,Function.comp_def,List.all_eq_true]
  have special :
      (xs.zip (xs.map allPrivateIdentifiersValid)).all (fun (c,visit) =>
          if c.symbol == some .PrivateIdentifier then (identifierStringValue c).any scope.contains
          else visit scope) = true ↔
      ∀ x ∈ xs, if x.symbol == some .PrivateIdentifier then Bound scope (identifierStringValue x)
        else allPrivateIdentifiersValid x scope = true := by
    have self : xs.zip (xs.map allPrivateIdentifiersValid) =
        xs.map fun x => (x,allPrivateIdentifiersValid x) := by
      clear plain
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons,List.zip_cons_cons,ih]
    rw [self,List.all_map,List.all_eq_true]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    simp only [Function.comp_apply]
    split
    · simp [Bound,Option.any_eq_true,and_comm]
    · rfl
  conv => lhs; unfold allPrivateIdentifiersValid; rw [Node.fold,Supplemental.fold_children]
  by_cases body : k = .ClassBody
  · subst k
    simp only [uses,useSite,Bool.false_and,Bool.false_eq_true,ite_false]
    exact plain (scope ++ privateBoundIdentifiers (.production .ClassBody ts ρ xs))
  have outer : locals (.production k ts ρ xs) = [] := by simp [locals,Node.symbol,body]
  rw [outer,List.append_nil]
  by_cases test : useSite k = true
  · simp only [uses,test,Bool.true_and]
    cases k <;> first | contradiction | exact special
  · simp only [uses,Bool.eq_false_iff.mpr test,Bool.false_and,Bool.false_eq_true,ite_false]
    cases k <;> first | contradiction | exact plain scope

theorem body_scope (ts : Stream) (ρ : Env) (xs : List Node) (scope : List JSString) :
    let b := Node.production .ClassBody ts ρ xs
    allPrivateIdentifiersValid b scope = true ↔
      ∀ x ∈ xs, allPrivateIdentifiersValid x (scope ++ privateBoundIdentifiers b) = true := by
  intro b
  rw [step]
  simp only [uses,useSite,Bool.false_and,Bool.false_eq_true,ite_false]
  rfl

theorem scope_iff (tree : Node) (scope : List JSString) :
    allPrivateIdentifiersValid tree scope = true ↔
      ∀ name, Free tree name → Bound scope name := by
  induction tree using Supplemental.childrenInduction generalizing scope with
  | step tree ih =>
    cases tree with
    | terminal | token => exact ⟨fun _ _ use => (by cases use),fun _ => rfl⟩
    | production k ts ρ xs =>
      rw [step]
      constructor
      · intro ok name use
        cases use with
        | direct mem site => simpa only [site,ite_true] using ok _ mem
        | nested mem pass sub unbound =>
          have found := ok _ mem
          rw [pass,ite_eq_right (by decide)] at found
          obtain ⟨s,mem,eq⟩ := (ih _ mem _).mp found _ sub
          rcases List.mem_append.mp mem with outer|inner
          · exact ⟨s,outer,eq⟩
          · exact (unbound s inner eq).elim
      · intro ok x mem
        split
        · exact ok _ (.direct mem ‹_›)
        · rename_i no
          apply (ih x mem _).mpr
          intro name sub
          by_cases inner : Bound (locals (.production k ts ρ xs)) name
          · obtain ⟨s,h,eq⟩ := inner
            exact ⟨s,List.mem_append_right _ h,eq⟩
          obtain ⟨s,h,eq⟩ := ok _ (.nested mem (Bool.eq_false_iff.mpr no) sub
            (fun s hs e => inner ⟨s,hs,e⟩))
          exact ⟨s,List.mem_append_left _ h,eq⟩

theorem closed_iff (tree : Node) :
    allPrivateIdentifiersValid tree [] = true ↔ ∀ name, ¬Free tree name := by
  simp [scope_iff,Bound]

theorem congr_scope {left right : List JSString}
    (agree : ∀ s, s ∈ left ↔ s ∈ right) :
    allPrivateIdentifiersValid tree left = allPrivateIdentifiersValid tree right := by
  apply Bool.eq_iff_iff.mpr
  simp only [scope_iff,Bound,agree]

end Ecma262.Grammar.ClassEarlyAudit
