module

public import Ecma262.Grammar.Tree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.PatternEarlyAudit
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- The immediate projection of the generated grammar. Calls retain
the actual In bit for defaults, where a surrounding NoIn context must
not suppress the operator. Lookaheads and gaps contribute no nodes. -/
inductive Slot where
  | word (spelling : List Nat)
  | child (goal : NT)
  | init (allowIn : Bool)
  deriving DecidableEq

def call (nt : NT) (env : Env) : Slot :=
  if nt == .Initializer then .init (env .In) else .child nt

def slot : Node → Slot
  | .terminal span => .word (spelling span)
  | .token k .. => .child k
  | .production k _ env _ => call k env

private def choices (c : Config) (ρ : Env) : Atom → List (List Slot)
  | .word w => [[.word w]]
  | .call k args => [[call k (bindArgs c ρ args)]]
  | .token k _ => [[.child k]]
  | .opt a => [] :: choices c ρ a
  | _ => [[]]

private def allowed : Atom → Bool
  | .chars _ | .char _ => false
  | .opt a => allowed a
  | _ => true

private def paths (c : Config) (ρ : Env) : List Atom → List (List Slot)
  | [] => [[]]
  | a :: tail => (choices c ρ a).flatMap fun xs => (paths c ρ tail).map (xs ++ ·)

variable {c : Config} {ρ : Env} {nt : NT} {args : List Argument} {ts rest : Stream}

private theorem projected {atoms : List Atom}
    (d : Derivation c (productions c) ρ atoms ts rest)
    (syn : atoms.all allowed = true) : d.forest.map slot ∈ paths c ρ atoms := by
  induction d <;> simp only [List.all_nil,List.all_cons,allowed,Bool.true_and,Bool.false_and,Bool.false_eq_true] at syn
  case word h next ih =>
    simp [Derivation.forest,slot,spelling,h,paths,choices,ih syn]
  case skip next ih =>
    simp only [paths,choices,List.flatMap_cons,List.mem_append,List.nil_append]
    exact .inl (List.mem_map.mpr ⟨_,ih (Bool.and_eq_true_iff.mp syn).2,rfl⟩)
  case take next ih =>
    rw [paths,choices,List.flatMap_cons]
    exact List.mem_append_right _ (ih syn)
  all_goals simp [Derivation.forest,slot,paths,choices, *]

private def rows (c : Config) (nt : NT) (ρ : Env) : List (List Slot) :=
  (productions c nt).flatMap fun r => paths c ρ r.rhs

private theorem layout (p : Parse c nt args ts)
    (syn : (productions c nt).all (fun r => r.rhs.all allowed) = true) :
    (root p).children.map slot ∈ rows c nt (bindArgs c (fun _ => false) args) := by
  cases p with | call rule _ sub _ tail =>
    cases tail
    exact List.mem_flatMap.mpr ⟨_,rule,projected sub (List.all_eq_true.mp syn _ rule)⟩

/-- Both syntactic families share the same nesting and separators,
but their rest targets are different. -/
inductive Family where
  | assignment
  | binding

def Family.obj : Family → NT
  | .assignment => .ObjectAssignmentPattern
  | .binding => .ObjectBindingPattern

def Family.array : Family → NT
  | .assignment => .ArrayAssignmentPattern
  | .binding => .ArrayBindingPattern

def Family.members : Family → NT
  | .assignment => .AssignmentPropertyList
  | .binding => .BindingPropertyList

def Family.items : Family → NT
  | .assignment => .AssignmentElementList
  | .binding => .BindingElementList

def Family.property : Family → NT
  | .assignment => .AssignmentRestProperty
  | .binding => .BindingRestProperty

def Family.element : Family → NT
  | .assignment => .AssignmentRestElement
  | .binding => .BindingRestElement

def objectRows (k : Family) : List (List Slot) :=
  let props := Slot.child k.members
  let rest := Slot.child k.property
  [[],[rest],[props],[props,.word [44]],[props,.word [44],rest]].map
    fun inner => .word [123] :: inner ++ [.word [125]]

def arrayRows (k : Family) : List (List Slot) :=
  let items := Slot.child k.items
  let rest := Slot.child k.element
  let holes := Slot.child .Elision
  let tail := [[],[rest],[holes],[holes,rest]]
  (tail ++ [[items]] ++ tail.map fun more => items :: .word [44] :: more).map
    fun inner => .word [91] :: inner ++ [.word [93]]

theorem objects (k : Family) (p : Parse c k.obj args ts) :
    (root p).children.map slot ∈ objectRows k := by
  cases k <;> exact layout p rfl

theorem arrays (k : Family) (p : Parse c k.array args ts) :
    (root p).children.map slot ∈ arrayRows k := by
  cases k <;> exact layout p rfl


/-- If a rest clause occurs it is immediately followed by the closing
delimiter. Neither family admits a comma, an elision or another element
after the rest. The statement is about the parsed children, not a count
of the generated rules. -/
theorem object_rest_last (k : Family) (p : Parse c k.obj args ts)
    (mem : Slot.child k.property ∈ (root p).children.map slot) :
    ∃ before, (root p).children.map slot = before ++ [.child k.property,.word [125]] := by
  have h := objects k p
  generalize (root p).children.map slot = xs at h mem ⊢
  simp only [objectRows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  have diff : k.property ≠ k.members := by cases k <;> decide
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [diff] at mem
  · exact ⟨[.word [123]],rfl⟩
  · exact ⟨[.word [123],.child k.members,.word [44]],rfl⟩

theorem array_rest_last (k : Family) (p : Parse c k.array args ts)
    (mem : Slot.child k.element ∈ (root p).children.map slot) :
    ∃ before, (root p).children.map slot = before ++ [.child k.element,.word [93]] := by
  have h := arrays k p
  generalize (root p).children.map slot = xs at h mem ⊢
  simp only [arrayRows,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  have diff : k.element ≠ k.items := by cases k <;> decide
  have gap : k.element ≠ .Elision := by cases k <;> decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [diff,gap] at mem
  · exact ⟨[.word [91]],rfl⟩
  · exact ⟨[.word [91],.child .Elision],rfl⟩
  · exact ⟨[.word [91],.child k.items,.word [44]],rfl⟩
  · exact ⟨[.word [91],.child k.items,.word [44],.child .Elision],rfl⟩

theorem binding_property (p : Parse c .BindingRestProperty args ts) :
    (root p).children.map slot = [.word [46,46,46],.child .BindingIdentifier] := by
  exact List.mem_singleton.mp (layout p rfl)

theorem binding_element (p : Parse c .BindingRestElement args ts) :
    (root p).children.map slot = [.word [46,46,46],.child .BindingIdentifier] ∨
    (root p).children.map slot = [.word [46,46,46],.child .BindingPattern] := by
  have h : (root p).children.map slot ∈ [[.word [46,46,46],.child .BindingIdentifier],
      [.word [46,46,46],.child .BindingPattern]] := layout p rfl
  simpa using h

theorem binding_default (p : Parse c .BindingElement args ts) :
    (root p).children.map slot ∈ [[.child .SingleNameBinding],[.child .BindingPattern],
      [.child .BindingPattern,.init true]] := layout p rfl

theorem identifier_default (p : Parse c .SingleNameBinding args ts) :
    (root p).children.map slot ∈ [[.child .BindingIdentifier],
      [.child .BindingIdentifier,.init true]] := layout p rfl

theorem assignment_default (p : Parse c .AssignmentElement args ts) :
    (root p).children.map slot ∈ [[.child .DestructuringAssignmentTarget],
      [.child .DestructuringAssignmentTarget,.init true]] := layout p rfl

theorem property_default (p : Parse c .AssignmentProperty args ts) :
    (root p).children.map slot ∈ [[.child .IdentifierReference],
      [.child .IdentifierReference,.init true],
      [.child .PropertyName,.word [58],.child .AssignmentElement]] := layout p rfl

theorem declaration_default (k : NT) (decl : k = .VariableDeclaration ∨ k = .LexicalBinding)
    (p : Parse c k args ts) :
    let allow := bindArgs c (fun _ => false) args .In
    (root p).children.map slot ∈ [[.child .BindingIdentifier],[.child .BindingIdentifier,.init allow],
      [.child .BindingPattern,.init allow]] := by
  rcases decl with rfl | rfl <;> exact layout p rfl

end Ecma262.Grammar.PatternEarlyAudit
