module

public import Ecma262.Runtime.EnvironmentRecords.Live

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- Where the declarative component is stored. Rebuilding a record
keeps its function, module or global fields intact. -/
inductive Container where
  | plain
  | function (f : FunctionEnv)
  | module (m : ModuleEnv)
  | global (g : GlobalEnv)

namespace Container

def embed (c : Container) (d : Declarative) : Environment :=
  match c with
  | .plain => .declarative d
  | .function f => .function {f with toDeclarative := d}
  | .module m => .module {m with toDeclarative := d}
  | .global g => .global {g with declarative := d}

def unlinked (c : Container) (n : JSString) : Prop :=
  match c with
  | .module m => m.imports n = none
  | _ => True

def canDelete : Container → Prop
  | .module _ => False
  | _ => True

variable {c : Container} {d : Declarative} {n : JSString} {k : BindingKind}
    {h after : Heap} {δ : Dispatch} {i : EnvId}

theorem routes (free : c.unlinked n) (present : d.hasBinding n) :
    bindingTarget n (c.embed d) = .localPart d c.embed := by
  cases c with
  | plain | function => rfl
  | module m =>
    change m.imports n = none at free
    simp [bindingTarget,embed,free]
    rfl
  | global g =>
    simp [bindingTarget,embed,hasLexicalDeclaration,present]
    rfl

theorem recognizes (r : Realm) (present : d.hasBinding n) :
    hasBinding r (c.embed d) n = .done true := by
  cases c <;> simp [hasBinding,embed,hasLexicalDeclaration,ModuleEnv.hasBinding,present] <;> rfl

theorem create_iff (record : h.envs i = some (c.embed d))
    (free : c.unlinked n) (empty : d.bindings n = none) :
    Runs δ h (createBinding i n k) after out ↔
      after = store h i (c.embed (d.put n (some ⟨k,none⟩))) ∧ out = .ok () := by
  have absent : d.hasBinding n = false := by simp [Declarative.hasBinding,empty]
  simp only [createBinding,bind,read_at record]
  cases c with
  | plain | function =>
    simp only [embed,bindingTarget,absent,Bool.false_eq_true,ite_false]
    exact write_iff record
  | module m =>
    change m.imports n = none at free
    simp only [embed,bindingTarget,free,absent,Bool.false_eq_true,ite_false]
    exact write_iff record
  | global g =>
    simp only [embed,hasLexicalDeclaration,absent,Bool.false_eq_true,ite_false,
      write_iff record]

theorem initialize_iff (record : h.envs i = some (c.embed d))
    (free : c.unlinked n) (waiting : d.bindings n = some ⟨k,none⟩) :
    Runs δ h (initializeBinding i n v) after out ↔
      after = store h i (c.embed (d.put n (some ⟨k,some v⟩))) ∧ out = .ok () := by
  have present : d.hasBinding n := by simp [Declarative.hasBinding,waiting]
  simp only [initializeBinding,bind,read_at record,routes free present,waiting]
  exact write_iff record

theorem set_iff (record : h.envs i = some (c.embed d))
    (free : c.unlinked n) (present : d.hasBinding n) :
    Runs δ h (setMutableBinding i n v s) after out ↔
      match d.setMutable n v s with
      | .ok d' => after = store h i (c.embed d') ∧ out = .ok ()
      | .error fault => after = h ∧ out = .error (.fault fault) := by
  simp only [setMutableBinding,bind,read_at record,routes free present]
  cases d.setMutable n v s with
  | ok d' => exact write_iff record
  | error err => exact finish_iff

theorem delete_iff (record : h.envs i = some (c.embed d)) (free : c.unlinked n)
    (permitted : c.canDelete) (present : d.hasBinding n) :
    Runs δ h (deleteBinding i n) after out ↔
      after = store h i (c.embed (d.delete n present).2) ∧ out = .ok (d.delete n present).1 := by
  have route := routes free present
  have result : Runs δ h (Program.bind (writeEnv i (c.embed (d.delete n present).2))
        (fun _ => .done (d.delete n present).1)) after out ↔
      after = store h i (c.embed (d.delete n present).2) ∧ out = .ok (d.delete n present).1 := by
    simp [Conventions.question_iff,write_iff record,Program.done,finish_iff]
  simp only [deleteBinding,bind,read_at record]
  cases c with
  | module => contradiction
  | _ =>
    simp only [embed] at route ⊢
    rw [route]
    simp only [present,dite_true]
    exact result

theorem lifecycle (record : h.envs i = some (c.embed d)) (free : c.unlinked n)
    (empty : d.bindings n = none) (k : BindingKind) (v : Value) (r : Realm) (δ : Dispatch) :
    ∃ allocated initialized,
      Runs δ h (createBinding i n k) allocated (.ok ()) ∧
      Runs δ allocated (hasBinding r (c.embed (d.put n (some ⟨k,none⟩))) n) allocated (.ok true) ∧
      (∀ s, Runs δ allocated (getBindingValue i n s) allocated (.error (.fault .referenceError))) ∧
      (∀ s, Runs δ allocated (setMutableBinding i n v s) allocated (.error (.fault .referenceError))) ∧
      Runs δ allocated (initializeBinding i n v) initialized (.ok ()) ∧
      (∀ s, Runs δ initialized (getBindingValue i n s) initialized (.ok v)) ∧
      initialized = store h i (c.embed (d.put n (some ⟨k,some v⟩))) := by
  let waiting := d.put n (some ⟨k,none⟩)
  let ready := waiting.put n (some ⟨k,some v⟩)
  let allocated := store h i (c.embed waiting)
  let initialized := store allocated i (c.embed ready)
  have first : waiting.bindings n = some ⟨k,none⟩ := by simp [waiting,Declarative.put]
  have second : ready.bindings n = some ⟨k,some v⟩ := by simp [ready,Declarative.put]
  have before : waiting.hasBinding n := by simp [Declarative.hasBinding,first]
  have done : ready.hasBinding n := by simp [Declarative.hasBinding,second]
  have a : allocated.envs i = some (c.embed waiting) := at_store
  have b : initialized.envs i = some (c.embed ready) := at_store
  refine ⟨allocated,initialized,(create_iff record free empty).mpr ⟨rfl,rfl⟩,?_,?_,?_,
    (initialize_iff a free first).mpr ⟨rfl,rfl⟩,?_,?_⟩
  · rw [recognizes _ before]
    exact .done
  · intro s
    exact read_value_iff.mpr (.uninitialized a (routes free before) first)
  · intro s
    rw [set_iff a free before,Declarative.tdz_write _ _ _ first]
    exact ⟨rfl,rfl⟩
  · intro s
    exact read_value_iff.mpr (.direct b (routes free done) second)
  · unfold initialized allocated
    rw [replace]
    have eq : ready = d.put n (some ⟨k,some v⟩) := by
      unfold ready waiting Declarative.put
      congr 1
      funext x
      by_cases same : x = n <;> simp [same]
    rw [eq]

end Container
end Ecma262.Runtime.EnvironmentRecords
