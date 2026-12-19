module

public import Ecma262.Runtime.FunctionExecution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionAudit

open ScriptSyntax

/-- LexicallyScopedDeclarations of a StatementList is concatenation in
source order. In particular it does not partition declarations by kind. -/
theorem list_order (items : List ScriptBody) :
    blockDecls (ScriptBody.list items) = items.flatMap blockDecls := rfl

/-- The case clauses before and after a default share a lexical environment.
Combining their statement lists preserves exactly the same declarations
as one uninterrupted list, including the captured closure constructors. -/
theorem case_order (clauses : List (List ScriptBody)) :
    blockDecls (ScriptBody.list (clauses.map ScriptBody.list)) =
      blockDecls (ScriptBody.list clauses.flatten) := by
  induction clauses with
  | nil => rfl
  | cons xs xss ih =>
    simp only [list_order,List.map_cons,List.flatMap_cons,List.flatten_cons,
      List.flatMap_append] at *
    rw [ih]

abbrev Factory := EnvId → Option PrivateEnv → Program ObjectId

/-- An occurrence is selected precisely when no later function with the
same name appears. A later var declaration is irrelevant. -/
def LastFunction (vars : List VarScoped) (name : JSString) (make : Factory) : Prop :=
  ∃ before after, vars = before ++ .function name make :: after ∧
    ∀ other, VarScoped.function name other ∉ after

private theorem seen (selected : List (JSString × Factory)) (name : JSString) :
    selected.any (fun p => p.1 == name) = true ↔ name ∈ selected.map Prod.fst := by
  simp only [List.any_eq_true,beq_iff_eq,List.mem_map]

private theorem select_cons (name : JSString) (make : Factory) (vars : List VarScoped) :
    functionsToInitialize (.function name make :: vars) =
      if name ∈ (functionsToInitialize vars).map Prod.fst then functionsToInitialize vars
      else (name,make) :: functionsToInitialize vars := by
  simp only [functionsToInitialize,List.foldr_cons,seen]

theorem selected_names (vars : List VarScoped) (name : JSString) :
    name ∈ (functionsToInitialize vars).map Prod.fst ↔
      ∃ make, VarScoped.function name make ∈ vars := by
  induction vars with
  | nil => simp [functionsToInitialize]
  | cons d vars ih =>
    cases d with
    | binding ns =>
      change name ∈ (functionsToInitialize vars).map Prod.fst ↔ _
      simpa using ih
    | function k f =>
      rw [select_cons]
      by_cases h : name = k
      · subst k
        split <;> simp_all
      · split <;> simp [h,ih]

theorem selected_unique (vars : List VarScoped) :
    ((functionsToInitialize vars).map Prod.fst).Nodup := by
  induction vars with
  | nil => exact .nil
  | cons d vars ih =>
    cases d with
    | binding ns => exact ih
    | function name make =>
      rw [select_cons]
      split
      · exact ih
      · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem selected_order (vars : List VarScoped) :
    ((functionsToInitialize vars).map (fun (n,f) => VarScoped.function n f)).Sublist vars := by
  induction vars with
  | nil => exact .slnil
  | cons d vars ih =>
    cases d with
    | binding ns => exact .cons _ ih
    | function name make =>
      rw [select_cons]
      split
      · exact .cons _ ih
      · exact .cons_cons _ ih

private theorem last_cons (d : VarScoped) (vars : List VarScoped) (n : JSString) (f : Factory) :
    LastFunction (d :: vars) n f ↔
      (d = .function n f ∧ ∀ g, VarScoped.function n g ∉ vars) ∨ LastFunction vars n f := by
  constructor
  · rintro ⟨before,after,h,final⟩
    cases before with
    | nil =>
      cases h
      exact .inl ⟨rfl,final⟩
    | cons a as =>
      exact .inr ⟨as,after,(List.cons.inj h).2,final⟩
  · rintro (⟨rfl,h⟩|⟨before,after,h,final⟩)
    · exact ⟨[],vars,rfl,h⟩
    · exact ⟨d :: before,after,congrArg (List.cons d) h,final⟩

theorem selected_iff (vars : List VarScoped) (name : JSString) (make : Factory) :
    (name,make) ∈ functionsToInitialize vars ↔ LastFunction vars name make := by
  induction vars with
  | nil => simp [functionsToInitialize,LastFunction]
  | cons d vars ih =>
    rw [last_cons]
    cases d with
    | binding ns =>
      change (name,make) ∈ functionsToInitialize vars ↔ _
      simpa using ih
    | function k f =>
      rw [select_cons]
      by_cases h : k = name
      · subst k
        split
        · rename_i h
          rw [selected_names] at h
          obtain ⟨g,mem⟩ := h
          have later : ¬ (∀ f, VarScoped.function name f ∉ vars) := fun h => h g mem
          simpa [later] using ih
        · rename_i h
          rw [selected_names] at h
          simp [not_exists.mp h,ih,eq_comm]
      · split <;> simp [h,Ne.symm h,ih]

/-- Test the argument-object decision directly against all declarations,
without presupposing anything about duplicate declarations or their order. -/
theorem needs_arguments (mode : ThisMode) (params : List JSString) (expressions : Bool)
    (vars : List VarScoped) (lex : List LexicalName) :
    argumentsObjectNeeded mode params expressions ((functionsToInitialize vars).map Prod.fst)
      (lex.map LexicalName.name) = true ↔
      mode ≠ .lexical ∧ lit "arguments" ∉ params ∧
        (expressions = true ∨ ((∀ f, VarScoped.function (lit "arguments") f ∉ vars) ∧
          ∀ d ∈ lex, d.name ≠ lit "arguments")) := by
  cases mode <;> simp [argumentsObjectNeeded,selected_names]

private abbrev MappingState := List JSString × List (JSString × Nat)

/-- Expose both components of the state of the actual for-loop in
CreateMappedArgumentsObject. In particular the seen set is updated even
for formal parameters without an actual argument. -/
private def scan (count : Nat) (items : List (JSString × Nat)) (state : MappingState) :
    MappingState := Id.run do
  let mut seen := state.1
  let mut pairs := state.2
  for (name,i) in items do
    unless seen.contains name do
      seen := name :: seen
      if i < count then pairs := (name,i) :: pairs
  return (seen,pairs)

private theorem scan_cons (count : Nat) (xs : List (JSString × Nat)) (n : JSString) (i : Nat)
    (s : MappingState) :
    scan count ((n,i) :: xs) s =
      scan count xs (if s.1.contains n then s
        else (n :: s.1, if i < count then (n,i) :: s.2 else s.2)) := by
  by_cases h : n ∈ s.1
  · simp [scan,h]
  · by_cases k : i < count <;> simp [scan,h,k]

private theorem scan_append (count : Nat) (xs ys : List (JSString × Nat)) (s : MappingState) :
    scan count (xs ++ ys) s = scan count ys (scan count xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨n,i⟩ := p
    rw [List.cons_append,scan_cons,scan_cons count xs,ih]

private def mappingsFrom (names : List JSString) (count offset : Nat) :=
  scan count (names.zipIdx offset).reverse ([],[])

private theorem mappings_cons (names : List JSString) (count offset : Nat) (n : JSString) :
    mappingsFrom (n :: names) count offset =
      let s := mappingsFrom names count (offset+1)
      if s.1.contains n then s
      else (n :: s.1, if offset < count then (n,offset) :: s.2 else s.2) := by
  unfold mappingsFrom
  rw [List.zipIdx_cons,List.reverse_cons,scan_append,scan_cons]
  rfl

private theorem seen_names (names : List JSString) (count offset : Nat) (n : JSString) :
    n ∈ (mappingsFrom names count offset).1 ↔ n ∈ names := by
  induction names generalizing offset n with
  | nil => exact Iff.rfl
  | cons k names ih =>
    rw [mappings_cons]
    dsimp only
    split
    · rename_i seenK
      rw [List.contains_iff_mem,ih (offset+1) k] at seenK
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ seenK) id⟩
    · simp only [List.mem_cons,ih]

private theorem mapping_step (names : List JSString) (offset count i : Nat) (n k : JSString) :
    (n,i) ∈ (mappingsFrom (k :: names) count offset).2 ↔
      (n = k ∧ i = offset ∧ k ∉ names ∧ offset < count) ∨
      (n,i) ∈ (mappingsFrom names count (offset+1)).2 := by
  rw [mappings_cons]
  by_cases h : k ∈ names
  · simp [seen_names,h]
  · by_cases j : offset < count <;> simp [seen_names,h,j]

private theorem mapping_iff (names : List JSString) (count offset i : Nat) (n : JSString) :
    (n,i) ∈ (mappingsFrom names count offset).2 ↔
      i < count ∧ ∃ before after, names = before ++ n :: after ∧
        n ∉ after ∧ i = offset + before.length := by
  induction names generalizing offset with
  | nil =>
    change (n,i) ∈ ([] : List (JSString × Nat)) ↔ _
    simp
  | cons k names ih =>
    rw [mapping_step,ih]
    constructor
    · rintro (⟨rfl,rfl,last,lt⟩|⟨lt,before,after,rfl,last,idx⟩)
      · exact ⟨lt,[],names,rfl,last,rfl⟩
      · exact ⟨lt,k::before,after,rfl,last,by rw [List.length_cons]; omega⟩
    · rintro ⟨lt,before,after,eq,last,idx⟩
      cases before with
      | nil =>
        cases eq
        exact .inl ⟨rfl,idx,last,by simpa [idx] using lt⟩
      | cons _ before =>
        exact .inr ⟨lt,before,after,(List.cons.inj eq).2,last,by rw [List.length_cons] at idx; omega⟩

/-- The actual arguments object aliases a parameter binding exactly at
the final formal occurrence of that name, provided its index has a
corresponding actual argument. No earlier duplicate is substituted if
the last occurrence is missing from the supplied argument list. -/
theorem parameter_alias (names : List JSString) (count i : Nat) (n : JSString) :
    (n,i) ∈ parameterMappings names count ↔
      i < count ∧ ∃ before after, names = before ++ n :: after ∧
        n ∉ after ∧ i = before.length := by
  change (n,i) ∈ (mappingsFrom names count 0).2.reverse ↔ _
  rw [List.mem_reverse,mapping_iff]
  simp only [Nat.zero_add]

end Ecma262.Runtime.FunctionAudit
