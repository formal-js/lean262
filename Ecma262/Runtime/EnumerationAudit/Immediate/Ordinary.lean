module

public import Ecma262.Runtime.EnumerationAudit.Immediate.Loop
public import Ecma262.Runtime.EnumerationAudit

@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

/-- This subclass has ordinary behavior for the relevant three methods.
It places no restriction on the rest of the heap. -/
def plainFlavor : Flavor → Bool
  | .ordinary | .array | .immutablePrototype | .bound .. | .function .. | .builtin .. | .revoker .. =>
    true
  | _ => false

def Plain (c : Cell) : Prop := plainFlavor c.flavor = true ∧ c.typedArray = none

inductive OrdinaryChain (h : Heap) : Option ObjectId → Prop
  | root : OrdinaryChain h none
  | link (found : h.objects obj = some c) (plain : Plain c)
      (outer : OrdinaryChain h c.base.prototype) : OrdinaryChain h (some obj)

def PlainMethods (δ : Dispatch) : Prop :=
  ∀ {α : Type} (query : Query α) {c : Cell}, Plain c → ∀ stack obj,
    δ.body stack obj c query.method = some (.done (query.value c.base))

theorem runtime_plain (r : Realm) (host : Host) (sort : Option Sort.Policy)
    (opts : ScriptSyntax.Options) : PlainMethods (runtimeDispatch r host sort opts) := by
  intro α query cell plain stack obj
  have ok := plain.1
  simp only [runtimeDispatch,plain.2,Option.isSome_none,Bool.false_eq_true,ite_false,objectDispatch]
  cases flavor : cell.flavor <;> rw [flavor] at ok <;>
    first | contradiction | cases query <;> rfl

variable {δ : Dispatch} {m h final : Heap} {s : ForInIterator} {f g : Frontier}
    {id obj : ObjectId} {c : Cell}

theorem Holds.plain (holds : Holds m id s h) (live : m.objects obj = some c) (good : Plain c) :
    ∃ slot, h.objects obj = some slot ∧ Plain slot ∧ slot.base = c.base := by
  by_cases same : obj = id
  · subst obj
    obtain ⟨_,present,rfl⟩ := holds
    cases Option.some.inj (live.symm.trans present)
    exact ⟨{c with forInIterator := some s},by simp [cursorHeap],good,rfl⟩
  exact ⟨c,(holds.other same).trans live,good,rfl⟩

theorem plain_iff (methods : PlainMethods δ) (query : Query α)
    (live : m.objects obj = some c) (good : Plain c) :
    Runs δ m (invoke obj query.method) final out ↔
      final = m ∧ out = .ok (query.value c.base) := by
  rw [Conventions.method_iff]
  constructor
  · rintro ⟨slot,body,found,program,run⟩
    cases Option.some.inj (found.symm.trans live)
    rw [methods query good] at program
    cases program; cases run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,live,methods query good _ _,.done⟩

theorem OrdinaryChain.access (chain : OrdinaryChain m current) (methods : PlainMethods δ) :
    PrivateAt δ id m current := by
  intro α query h final s obj out here holds run
  subst current
  cases chain with
  | link live good tail =>
    obtain ⟨slot,found,plain,base⟩ := holds.plain live good
    obtain ⟨rfl,rfl⟩ := (plain_iff methods query found plain).mp run
    rw [base]
    exact ⟨_,(plain_iff methods query live good).mpr ⟨rfl,rfl⟩,holds,query.valid_value _⟩

theorem OrdinaryChain.advance (chain : OrdinaryChain m f.current)
    (methods : PlainMethods δ) (step : Process δ m f final g) :
    OrdinaryChain final g.current := by
  cases step with
  | ownKeys here _ get =>
    rw [here] at chain
    cases chain with
    | link live good outer =>
      obtain ⟨rfl,_⟩ := (plain_iff methods .snapshot live good).mp get
      simp only [here]; exact .link live good outer
  | refresh here _ get _ _ =>
    rw [here] at chain
    cases chain with
    | link live good outer =>
      obtain ⟨rfl,_⟩ := (plain_iff methods .snapshot live good).mp get
      simp only [here]; exact .link live good outer
  | shadowed => exact chain
  | @descriptor _ _ name _ _ _ _ _ here _ _ get =>
    rw [here] at chain
    cases chain with
    | link live good outer =>
      obtain ⟨rfl,_⟩ := (plain_iff methods (.descriptor name) live good).mp get
      unfold Frontier.process
      split <;> simp only [here] <;> exact .link live good outer
  | parent here _ get =>
    rw [here] at chain
    cases chain with
    | link live good outer =>
      obtain ⟨rfl,eq⟩ := (plain_iff methods .parent live good).mp get
      cases eq; exact outer

theorem OrdinaryChain.privateFrom (chain : OrdinaryChain m f.current)
    (methods : PlainMethods δ) : PrivateFrom δ id m f := by
  intro after last steps
  have ordinary : OrdinaryChain after last.current := by
    induction steps with
    | start => exact chain
    | more _ step ih => exact ih.advance methods step
  intro α q _ _ _ _ _ here holds run
  exact ordinary.access methods q here holds run

end Ecma262.Runtime.Enumeration.Immediate
