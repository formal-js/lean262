module

public import Ecma262.Runtime.ObjectIntegrity.Shape
public import Ecma262.Runtime.ObjectIntegrity.Trace
public import Ecma262.Runtime.ArrayInstances.Execution

@[expose] public section

namespace Ecma262.Runtime.ObjectIntegrity
open ReferenceRecords Invariants
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {δ : Dispatch} {level : Level} {c : Cell} {o : ObjectId}
    {k : Key} {ks : List Key} {p : Property} {h m z : Heap}
    {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def Gives (task : Effect α) (h z : Heap) (v : α) :=
  ∀ last out, task h last out ↔ last = z ∧ out = .ok v

theorem Gives.pure (h : Heap) (v : α) : Gives (success v) h h v := fun _ _ => Iff.rfl

theorem Gives.bind {task : Effect α} {next : α → Effect β} {x : α} {y : β}
    (first : Gives task h m x) (thenDo : Gives (next x) m z y) :
    Gives (followed task next) h z y := by
  intro last out
  constructor
  · rintro (⟨_,_,go,more⟩|⟨_,bad,rfl⟩)
    · obtain ⟨rfl,eq⟩ := (first _ _).mp go
      cases eq; exact (thenDo _ _).mp more
    · cases ((first _ _).mp bad).2
  · exact fun ok => .inl ⟨_,_,(first _ _).mpr ⟨rfl,rfl⟩,(thenDo _ _).mpr ok⟩

/-- Only the receiver's internal methods need to take the ordinary route.
Property values, accessors, the prototype and the rest of the heap may
be arbitrary. No getter, setter or prototype traversal is performed. -/
def Standard (δ : Dispatch) (o : ObjectId) (c : Cell) :=
  ∀ {α} (stack : ContextStack) (base : Ordinary) (op : Method α),
    δ.body stack o {c with base} op = ordinaryBody o {c with base} op

theorem standard (tag : c.flavor = .ordinary) (plain : c.typedArray = none) (o : ObjectId) :
    Standard (ecmaDispatch initial opts host policy) o c := by
  intro α stack base op
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,tag,plain]

theorem Standard.also (use : Standard δ o c) (base : Ordinary) :
    Standard δ o {c with base} := by
  intro α stack a op; exact use stack a op

theorem Standard.selected (use : Standard δ o c) (found : h.objects o = some c)
    {op : Method α} {prog : Program α} (body : ordinaryBody o c op = some prog) :
    method δ o op h z answer ↔ Runs δ h prog z answer := by
  have eq : δ.body h.contexts o c op = some prog := (use _ c.base op).trans body
  constructor
  · rintro ⟨_,_,live,actual,run⟩
    rw [found] at live; cases live
    rw [eq] at actual; cases actual; exact run
  · exact fun go => ⟨_,_,found,eq,go⟩

theorem Standard.read (use : Standard δ o c) (found : h.objects o = some c)
    {op : Method α} {v : α} (body : ordinaryBody o c op = some (.done v)) :
    Gives (method δ o op) h h v := by
  intro last out
  rw [use.selected found body]
  exact ArrayInstances.done_iff

theorem Standard.write (use : Standard δ o c) (found : h.objects o = some c)
    {op : Method Bool} {a : Ordinary}
    (body : ordinaryBody o c op = some (saveChange o c (true,a)))
    (stable : ∀ anc, Enumeration.changed anc c.base a = false) :
    Gives (method δ o op) h (replace h o {c with base := a}) true := by
  intro last out
  rw [use.selected found body,ArrayInstances.save_iff found]
  simp only [ite_true,store_base found _ stable]

theorem prevent (use : Standard δ o c) (found : h.objects o = some c) :
    Gives (method δ o .prevent) h (replace h o {c with base := c.base.preventExtensions}) true :=
  use.write found rfl (prevent_unchanged _)

theorem check (use : Standard δ o c) (found : h.objects o = some c) :
    Gives (method δ o .extensible) h h c.base.extensible := use.read found rfl

theorem protected_one (use : Standard δ o c) (found : h.objects o = some c)
    (seen : c.base.own k = some p) (level : Level) :
    Gives (change δ o level k) h (replace h o {c with base := c.base.put k (protect level p)}) true := by
  have unchanged1 : c.base.put k (protect level p) = modify level [k] c.base :=
    (modify_nil _ _).symm.trans (modify_cons seen level [])
  have defn : Gives (method δ o (.defineOwn k (descriptor level p))) h
      (replace h o {c with base := c.base.put k (protect level p)}) true := by
    apply use.write found
    · simp only [ordinaryBody,Ordinary.defineOwnProperty,seen,validate]
    · rw [unchanged1]; exact unchanged _ _ _
  have changed : Gives (ArrayMoves.update δ o (.defineOwn k (descriptor level p))) h
      (replace h o {c with base := c.base.put k (protect level p)}) () :=
    Gives.bind defn (.pure _ _)
  unfold change
  refine Gives.bind (x := ()) ?_ (.pure _ _)
  cases level with
  | sealed => exact changed
  | frozen =>
    have lookup := use.read found (op := .own k) (v := c.base.own k) rfl
    rw [seen] at lookup
    exact Gives.bind lookup changed

theorem protected_all (use : Standard δ o c) (found : h.objects o = some c)
    (mem : ∀ k ∈ ks, k ∈ c.base.order) (level : Level) :
    Gives (walk (change δ o level) ks) h (replace h o {c with base := modify level ks c.base}) true := by
  induction ks generalizing h c with
  | nil =>
    rw [walk,modify_nil,show {c with base := c.base} = c from rfl,replace_same found]
    exact .pure _ _
  | cons k ks ih =>
    obtain ⟨p,seen⟩ := Option.isSome_iff_exists.mp ((c.base.domain k).mp (mem k (.head _)))
    let a := c.base.put k (protect level p)
    have tail : ∀ j ∈ ks, j ∈ a.order := by
      intro j hj
      simpa [a,Ordinary.put,mem k (.head _)] using mem j (.tail _ hj)
    have rest := ih (use.also a) (replace_at h _ _) tail
    rw [replace_twice] at rest
    unfold a at rest
    dsimp only at rest
    rw [modify_cons seen] at rest
    rw [walk]
    exact Gives.bind (protected_one use found seen level) rest

theorem ordinary_set (use : Standard δ o c) (found : h.objects o = some c) (level : Level) :
    Gives (setLevel δ o level) h (replace h o {c with base := result level c.base}) true := by
  let a := c.base.preventExtensions
  have next : Standard δ o {c with base := a} := use.also a
  have seen := replace_at h o {c with base := a}
  have keys := next.read seen (op := .ownKeys) (v := c.base.ownPropertyKeys) rfl
  have mem : ∀ k ∈ c.base.ownPropertyKeys, k ∈ a.order :=
    fun k hk => (c.base.domain k).mpr ((ordinaryKeysDomain _ _).mp hk)
  have final := protected_all next seen mem level
  rw [replace_twice] at final
  unfold setLevel
  apply Gives.bind (prevent use found)
  exact Gives.bind keys final

theorem inspected_all (use : Standard δ o c) (found : h.objects o = some c)
    (level : Level) (ks : List Key) :
    Gives (walk (inspect δ o level) ks) h h (ks.all fun k => (c.base.own k).all (fixed level)) := by
  induction ks with
  | nil => rw [walk]; exact .pure _ _
  | cons k ks ih =>
    have lookup := use.read found (op := .own k) (v := c.base.own k) rfl
    rw [walk,List.all_cons]
    refine Gives.bind (Gives.bind lookup (.pure _ _)) ?_
    cases (c.base.own k).all (fixed level) with
    | false => exact .pure _ _
    | true => exact ih

theorem ordinary_test (use : Standard δ o c) (found : h.objects o = some c) (level : Level) :
    Gives (testLevel δ o level) h h (satisfies level c.base) := by
  unfold testLevel satisfies
  apply Gives.bind (check use found)
  cases c.base.extensible with
  | true => exact .pure _ _
  | false =>
    have keys := use.read found (op := .ownKeys) (v := c.base.ownPropertyKeys) rfl
    exact Gives.bind keys (inspected_all use found _ _)

end Ecma262.Runtime.ObjectIntegrity
