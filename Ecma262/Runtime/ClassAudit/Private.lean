module

public import Ecma262.Runtime.ClassAudit.Definition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ClassAudit.Private
open ClassDefinition ReferenceRecords

variable {δ : Dispatch} {h final : Heap} {acc : List PrivateName}

def names (xs : List JSString) (initial : List PrivateName) : Program (List PrivateName) := do
  let mut names := initial
  for description in xs do
    unless names.any (·.description == description) do
      let name ← Program.issue (.newPrivateName description)
      names := names ++ [name]
  return names

def batch (es : List ClassElementSyntax) (initial : List PrivateName) : Program (List PrivateName) := do
  let mut names := initial
  for element in es do
    for description in Grammar.privateBoundIdentifiers element.node do
      unless names.any (·.description == description) do
        let name ← Program.issue (.newPrivateName description)
        names := names ++ [name]
  return names

theorem batch_cons (e : ClassElementSyntax) (es : List ClassElementSyntax) :
    batch (e :: es) acc =
      Program.bind (names (Grammar.privateBoundIdentifiers e.node) acc) (batch es) := by
  simp only [batch,names,List.forIn_cons,Bind.bind,pure,Program.bind_assoc]
  rfl

theorem privateScope_batch (outer : Option PrivateEnv) (tree : ClassSyntax) :
    privateScope outer tree = Program.bind (batch tree.elements []) fun list =>
      Program.done (.scope (outer.getD .root) list) := by
  simp only [privateScope,batch,Bind.bind,pure,Program.bind_assoc]
  rfl

def assign : List JSString → Nat → List PrivateName → Nat × List PrivateName
  | [],next,acc => (next,acc)
  | desc :: rest,next,acc =>
    if acc.any (·.description == desc) then assign rest next acc
    else assign rest (next+1) (acc ++ [⟨next,desc⟩])

theorem assign_append (xs ys : List JSString) (next : Nat) (acc : List PrivateName) :
    assign (xs ++ ys) next acc =
      assign ys (assign xs next acc).1 (assign xs next acc).2 := by
  induction xs generalizing next acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,assign]
    split <;> exact ih _ _

def allocated (xs : List JSString) (acc : List PrivateName) : Effect (List PrivateName) :=
  fun h final out =>
    let result := assign xs h.nextPrivateName acc
    final = {h with nextPrivateName := result.1} ∧ out = .ok result.2


private def Evidence (h after : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .newPrivateName desc, out => after = {h with nextPrivateName := h.nextPrivateName + 1} ∧
      out = .ok ⟨h.nextPrivateName,desc⟩
  | _, _, _ => True

private theorem evidence {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd after out) :
    Evidence h after cmd out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

private theorem fresh (desc : JSString) (k : PrivateName → Program α) :
    run δ (Program.bind (Program.issue (.newPrivateName desc)) k) h final out ↔
    run δ (k ⟨h.nextPrivateName,desc⟩) {h with nextPrivateName := h.nextPrivateName+1} final out := by
  constructor
  · intro ok
    cases ok with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := evidence cmd
      exact tail
  · exact fun ok => Runs.step .newPrivateName ok

theorem names_cons (desc : JSString) (xs : List JSString) :
    names (desc :: xs) acc =
    (if acc.any (·.description == desc) then names xs acc
     else Program.bind (Program.issue (.newPrivateName desc)) fun x => names xs (acc ++ [x])) := by
  simp only [names,List.forIn_cons,Bind.bind,pure,Program.bind_assoc]
  split
  · rfl
  · simp only [Program.bind_assoc]
    rfl

theorem run_names (xs : List JSString) (acc : List PrivateName) :
    run δ (names xs acc) = allocated xs acc := by
  induction xs generalizing acc with
  | nil => exact run_done _
  | cons x xs ih =>
    rw [names_cons]
    funext h final out
    split
    · rw [ih]
      simp only [allocated,assign, *,ite_true]
    · rw [fresh,ih]
      simp only [allocated,assign, *,Bool.false_eq_true,ite_false]


def descriptions (es : List ClassElementSyntax) :=
  es.flatMap (fun e => Grammar.privateBoundIdentifiers e.node)

theorem run_batch (es : List ClassElementSyntax) (acc : List PrivateName) :
    run δ (batch es acc) = allocated (descriptions es) acc := by
  induction es generalizing acc with
  | nil => exact run_done _
  | cons e es ih =>
    rw [batch_cons,run_bind,run_names]
    funext h final out
    apply propext
    simp only [followed,ih,allocated,descriptions,List.flatMap_cons,assign_append]
    constructor
    · rintro (⟨_,_,⟨rfl,eq⟩,ok⟩|⟨_,⟨_,eq⟩,_⟩)
      · cases eq
        exact ok
      · contradiction
    · intro ok
      exact .inl ⟨_,_,⟨rfl,rfl⟩,ok⟩

theorem run_scope (outer : Option PrivateEnv) (tree : ClassSyntax) :
    run δ (privateScope outer tree) h final out ↔
    let result := assign (descriptions tree.elements) h.nextPrivateName []
    final = {h with nextPrivateName := result.1} ∧ out = .ok (.scope (outer.getD .root) result.2) := by
  rw [privateScope_batch,run_bind,run_batch]
  simp only [followed,allocated,run_done,success]
  constructor
  · rintro (⟨_,_,⟨rfl,eq⟩,ok⟩|⟨_,⟨_,eq⟩,_⟩)
    · cases eq
      exact ok
    · contradiction
  · intro ok
    exact .inl ⟨_,_,⟨rfl,rfl⟩,ok⟩


private theorem occurs {d : JSString} :
    acc.any (·.description == d) = true ↔ d ∈ acc.map PrivateName.description := by
  simp only [List.any_eq_true, List.mem_map]
  have eq (a b : JSString) : (a == b) = true ↔ a = b := by
    cases a; cases b; simp
  simp only [eq]

structure Unique (next : Nat) (names : List PrivateName) : Prop where
  descriptions : (names.map PrivateName.description).Nodup
  ordered : (names.map PrivateName.id).Pairwise (· < ·)
  bounded : ∀ n ∈ names, n.id < next

theorem Unique.add (h : Unique next acc) (fresh : ¬ acc.any (·.description == desc) = true) :
    Unique (next+1) (acc ++ [⟨next,desc⟩]) := by
  constructor
  · rw [List.map_append,List.nodup_append]
    refine ⟨h.descriptions,by simp,?_⟩
    simpa using (mt occurs.mpr fresh)
  · rw [List.map_append,List.pairwise_append]
    refine ⟨h.ordered,by simp,?_⟩
    simp
    exact h.bounded
  · intro n member
    rcases List.mem_append.mp member with old|last
    · exact Nat.lt_succ_of_lt (h.bounded _ old)
    · cases List.mem_singleton.mp last
      exact Nat.lt_succ_self _

theorem Unique.assign_names (xs : List JSString) (ok : Unique next acc) :
    Unique (assign xs next acc).1 (assign xs next acc).2 := by
  induction xs generalizing next acc with
  | nil => exact ok
  | cons d xs ih =>
    rw [assign]
    split
    · exact ih ok
    · exact ih (ok.add (by assumption))

theorem names_iff (xs : List JSString) (next : Nat) (acc : List PrivateName) (q : JSString) :
    q ∈ (assign xs next acc).2.map PrivateName.description ↔
      q ∈ acc.map PrivateName.description ∨ q ∈ xs := by
  induction xs generalizing next acc with
  | nil => simp [assign]
  | cons d xs ih =>
    rw [assign]
    split
    · rename_i found
      have present : d ∈ acc.map PrivateName.description := by
        exact occurs.mp found
      rw [ih,List.mem_cons]
      grind
    · rw [ih,List.map_append,List.mem_append,List.mem_cons]
      simp [or_assoc]

theorem fresh_names (xs : List JSString) (next : Nat) :
    let result := assign xs next []
    Unique result.1 result.2 ∧
      ∀ d, d ∈ result.2.map PrivateName.description ↔ d ∈ xs := by
  exact ⟨Unique.assign_names xs (by constructor <;> simp),fun d => by simpa using names_iff xs next [] d⟩

end Ecma262.Runtime.ClassAudit.Private
