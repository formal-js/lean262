module

public import Ecma262.Runtime.ForOfAudit.Head

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open ReferenceRecords EnvironmentRecords
open LoopAudit (instantiate allocateEnv install)

variable {δ : Dispatch} {r : Realm} {names : List JSString} {h mid final : Heap}
  {env : EnvId} {d : Declarative} {constant strict : Bool} {name : JSString}

def pending (constant : Bool) : Binding :=
  ⟨if constant then .immutableBinding true else .mutableBinding false,none⟩

def declare (constant : Bool) (names : List JSString) (d : Declarative) : Declarative :=
  {d with bindings := fun n => if n ∈ names then some (pending constant) else d.bindings n}

theorem declare_nil : declare constant [] d = d := by simp [declare]

theorem declare_cons : declare constant (name :: names) d =
    declare constant names (d.put name (some (pending constant))) := by
  simp only [declare,Declarative.put,List.mem_cons]
  congr 1
  funext n
  split <;> split <;> simp_all

/-- ForDeclarationBindingInstantiation performs only the designated
binding creations. It cannot change any existing environment or the
execution context when starting in a fresh record. -/
theorem instantiate_iff (distinct : names.Nodup)
    (absent : ∀ n ∈ names, d.bindings n = none) :
    instantiate δ env constant names (store h env (.declarative d)) final out ↔
      final = store h env (.declarative (declare constant names d)) ∧ out = .ok () := by
  induction names generalizing d with
  | nil => rw [declare_nil]; rfl
  | cons n ns ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    have free := absent _ (.head _)
    have next : ∀ t ∈ ns, (d.put n (some (pending constant))).bindings t = none := by
      intro t member
      have diff : t ≠ n := by rintro rfl; contradiction
      simp [Declarative.put,diff,absent _ (.tail _ member)]
    have step (last : Heap) (answer : Outcome Unit) :
        Runs δ (store h env (.declarative d)) (createBinding env n (pending constant).kind)
          last answer ↔ last = store h env (.declarative (d.put n (some (pending constant)))) ∧
            answer = .ok () := by
      erw [Container.create_iff (c := .plain) (d := d) at_store trivial free,replace]
      rfl
    rw [instantiate,declare_cons,← ih unique next]
    constructor
    · rintro (⟨_,_,one,rest⟩|⟨_,one,_⟩)
      · obtain ⟨rfl,_⟩ := (step _ _).mp one
        exact rest
      · have bad := ((step _ _).mp one).2
        contradiction
    · exact fun rest => .inl ⟨_,_,(step _ _).mpr ⟨rfl,rfl⟩,rest⟩

theorem fresh_environment (distinct : names.Nodup) :
    (followed (allocateEnv outer) fun i => followed (instantiate δ i constant names) fun _ =>
      success i) h final out ↔
    ∃ i, h.envs i = none ∧ final =
      store h i (.declarative (declare constant names (.create outer))) ∧ out = .ok i := by
  have created := fun i (last : Heap) (outcome : Outcome Unit) =>
    instantiate_iff (δ := δ) (h := h) (env := i) (constant := constant)
      (d := .create outer) (final := last) (out := outcome) distinct (fun _ _ => rfl)
  constructor
  · rintro (⟨_,_,⟨i,fresh,rfl,eq⟩,rest⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · cases eq
      rcases rest with ⟨_,_,ran,rfl,rfl⟩|⟨_,ran,_⟩
      · obtain ⟨rfl,_⟩ := (created _ _ _).mp ran
        exact ⟨_,fresh,rfl,rfl⟩
      · have bad := ((created _ _ _).mp ran).2
        contradiction
    · contradiction
  · rintro ⟨i,fresh,rfl,rfl⟩
    exact .inl ⟨_,i,⟨i,fresh,rfl,rfl⟩,.inl ⟨_,_,(created _ _ _).mpr ⟨rfl,rfl⟩,rfl,rfl⟩⟩

/-- The reference found for a loop name has exactly the environment
the disposal algorithm uses. No search of outer scopes can occur. -/
theorem resolve_local (top : h.contexts.head? = some ctx) (active : ctx.lexical = some env)
    (found : h.envs env = some (.declarative d)) (present : d.hasBinding name = true) :
    DeclarationAudit.resolve δ name strict h final out ↔
      final = h ∧ out = .ok ⟨.binding env name,strict⟩ := by
  exact DeclarationAudit.resolve_local (c := .plain) (d := d) top active found present

theorem tdz (n : JSString) (member : n ∈ names) :
    (declare false names (.create outer)).bindings n =
      some ⟨.mutableBinding false,none⟩ := by simp [declare,member,pending]

end Ecma262.Runtime.ForOfAudit
