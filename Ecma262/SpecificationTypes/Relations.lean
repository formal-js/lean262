module

public import Ecma262.Memory

@[expose] public section

namespace Ecma262.SpecificationTypes

/-- Specification sets, without a traversal order or a multiplicity
for each member. They also accommodate infinite event domains. -/
abbrev Collection (α : Type) := α → Prop

namespace Collection

def add (s : Collection α) (v : α) : Collection α := fun x => x = v ∨ s x
def remove (s : Collection α) (v : α) : Collection α := fun x => x ≠ v ∧ s x
def union (s t : Collection α) : Collection α := fun x => s x ∨ t x
def intersection (s t : Collection α) : Collection α := fun x => s x ∧ t x
def difference (s t : Collection α) : Collection α := fun x => s x ∧ ¬ t x

theorem same_members {s t : Collection α} : s = t ↔ ∀ x, s x ↔ t x :=
  ⟨by rintro rfl; exact fun _ => Iff.rfl, fun h => funext fun x => propext (h x)⟩

theorem unordered (s : Collection α) (x y : α) :
    (s.add x).add y = (s.add y).add x := by
  rw [same_members]
  intro z
  simp only [add,or_left_comm]

theorem unique (s : Collection α) (x : α) : (s.add x).add x = s.add x := by
  simp [same_members,add]

theorem subtract_singleton (s : Collection α) (x : α) :
    s.remove x = s.difference (fun a => a = x) := by
  simp [same_members,remove,difference,and_comm]

theorem partition (s t : Collection α) : union (s.intersection t) (s.difference t) = s := by
  rw [same_members]
  intro x
  by_cases m : t x <;> simp [union,intersection,difference,m]

end Collection

namespace Relation
open Memory

def graph (r : Rel α) : Collection (α × α) := fun (a,b) => r a b
def ofPairs (s : Collection (α × α)) : Rel α := fun a b => s (a,b)

theorem pairs (r : Rel α) (s : Collection (α × α)) :
    ofPairs (graph r) = r ∧ graph (ofPairs s) = s := ⟨rfl,rfl⟩

def Least (condition : Rel α → Prop) (r : Rel α) : Prop :=
  condition r ∧ ∀ q, condition q → ∀ a b, r a b → q a b

theorem least_iff (condition : Rel α → Prop) (r : Rel α) :
    Least condition r ↔ condition r ∧ ∀ a b, r a b ↔ ∀ q, condition q → q a b := by
  constructor
  · rintro ⟨ok,h⟩
    exact ⟨ok,fun a b => ⟨fun edge q hq => h q hq a b edge,fun h => h r ok⟩⟩
  · rintro ⟨ok,h⟩
    exact ⟨ok,fun q hq a b edge => (h a b).mp edge q hq⟩

theorem unique {condition : Rel α → Prop} (x : Least condition r) (y : Least condition q) :
    r = q := by
  funext a b
  exact propext ⟨x.2 q y.1 a b,y.2 r x.1 a b⟩

theorem strict_total (r : Rel α) :
    StrictTotal r ↔ (∀ a b, a = b ∨ r a b ∨ r b a) ∧
      (∀ a, ¬ r a a) ∧ (∀ a b c, r a b → r b c → r a c) := by
  constructor
  · rintro ⟨strict,total⟩
    exact ⟨fun a b => (Classical.em (a = b)).imp_right (total a b),strict⟩
  · rintro ⟨total,strict⟩
    exact ⟨strict,fun a b ne => (total a b).resolve_left ne⟩

theorem asymmetric (r : Rel α) (strict : StrictPartial r) (ab : r a b) : ¬r b a :=
  fun ba => strict.1 a (strict.2 a b a ab ba)

def closed (edges r : Rel α) : Prop :=
  (∀ a b, edges a b → r a b) ∧ (∀ a b c, r a b → r b c → r a c)

theorem path_least (edges : Rel α) : Least (closed edges) (Path edges) := by
  refine ⟨⟨fun _ _ h => .edge h, fun _ _ _ => Path.trans⟩,?_⟩
  intro q h a b p
  induction p with
  | edge x => exact h.1 _ _ x
  | trans _ _ left right => exact h.2 _ _ _ left right

/-- The relation used by valid executions is characterized without
assuming a finite domain or a choice of linear extension. -/
theorem happens_before (x : Execution E) (r : Rel E) :
    r = x.hb ↔ Least (closed x.edge) r :=
  ⟨by rintro rfl; exact path_least _,fun h => unique h (path_least _)⟩

end Relation
end Ecma262.SpecificationTypes
