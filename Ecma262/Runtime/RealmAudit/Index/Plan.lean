module

public import Ecma262.Runtime.RealmAudit.Index.Steps

@[expose] public section

namespace Ecma262.Runtime.RealmAudit.Index
open StandardObjects RealmStages
set_option maxRecDepth 8192

variable {r : Realm}

def Search (α : Type) := View → Option (α × View)
instance : Monad Search where
  pure x s := some (x,s)
  bind p k s := (p s).bind fun (x,t) => k x t

def Preserves (r : Realm) (q : Search α) :=
  ∀ {h : Heap} (s t : View) (x : α), Ready r h s → q s = some (x,t) → Ready r h t

variable {α β : Type}

theorem pure_safe (x : α) : Preserves r (pure x) := by
  intro before s t a good ok
  change some (x,s) = some (a,t) at ok
  cases ok
  exact good

theorem bind_safe {q : Search α} {g : α → Search β}
    (one : Preserves r q) (two : ∀ x, Preserves r (g x)) : Preserves r (q >>= g) := by
  intro before s t a good ok
  change (q s).bind (fun (x,u) => g x u) = some (a,t) at ok
  obtain ⟨⟨x,u⟩,start,finish⟩ := Option.bind_eq_some_iff.mp ok
  exact two x _ _ _ (one s u _ good start) finish

def unpack (a : α × View) : α × State := (a.1,state a.2)
def Agreement {r : Realm} (p : Segment r α) (q : Search α) :=
  ∀ s, (q s).map unpack = p.search (state s)

/-- Certification for a particular segment of the existing initializer.
The run on an indexed view must agree on failure as well as success,
including all heap fields, the fresh counter and the return value. -/
structure Plan {r : Realm} (p : Segment r α) where
  run : Search α
  agree : Agreement p run
  safe : Preserves r run

namespace Plan

theorem pure_ok (x : α) : Agreement (pure x : Segment r α) (pure x) := fun _ => rfl

def point (x : α) : Plan (pure x : Segment r α) := ⟨pure x,pure_ok x,pure_safe x⟩

theorem bind_ok {p : Segment r α} {f : α → Segment r β}
    {q : Search α} {g : α → Search β}
    (one : Agreement p q) (two : ∀ x, Agreement (f x) (g x)) :
    Agreement (p >>= f) (q >>= g) := by
  intro s
  change ((q s).bind (fun (x,t) => g x t)).map unpack =
    (p.search (state s)).bind fun (x,t) => (f x).search t
  rw [← one]
  cases q s
  · rfl
  · exact two _ _

def seq {p : Segment r α} {f : α → Segment r β} (a : Plan p) (b : ∀ x, Plan (f x)) :
    Plan (p >>= f) :=
  ⟨a.run >>= fun x => (b x).run,bind_ok a.agree (fun x => (b x).agree),
    bind_safe a.safe (fun x => (b x).safe)⟩

def loops (xs : List α) (initial : β) {body : α → β → Segment r (ForInStep β)}
    (b : ∀ x y, Plan (body x y)) : Plan (forIn xs initial body) where
  run := forIn xs initial (fun x y => (b x y).run)
  agree := by
    induction xs generalizing initial with
    | nil => exact pure_ok _
    | cons x xs ih =>
      rw [List.forIn_cons,List.forIn_cons]
      apply bind_ok (b x initial).agree
      intro step
      cases step with
      | done => exact pure_ok _
      | yield y => exact ih y

  safe := by
    induction xs generalizing initial with
    | nil => exact pure_safe _
    | cons x xs ih =>
      rw [List.forIn_cons]
      apply bind_safe (b x initial).safe
      intro step
      cases step with
      | done => exact pure_safe _
      | yield y => exact ih y

def cond (p : Prop) [Decidable p] {a b : Segment r α} (yes : Plan a) (no : Plan b) :
    Plan (if p then a else b) where
  run := if p then yes.run else no.run
  agree := by split; exact yes.agree; exact no.agree

  safe := by split; exact yes.safe; exact no.safe

def actions (xs : List Step) : Plan (Segment.steps r xs) where
  run := fun s => (execAll r s xs).map ((),·)
  agree := by
    intro s
    simp only [Segment.steps,← execAll_eq]
    cases execAll r s xs <;> rfl

  safe := by
    intro before s t x good h
    obtain ⟨_,eq,out⟩ := Option.map_eq_some_iff.mp h
    cases out
    exact good.steps eq

def make (op : Builtin) (n : Nat) (name : JSString) : Plan (Segment.make r op n name) where
  run := fun s => some (⟨s.next⟩,newFn s r op n name)
  agree := by
    intro s
    simp only [Option.map_some,unpack,newFn_eq]
    rfl

  safe := by
    intro before s t x good h
    cases h
    exact good.fn _ _ _

def lookup (o : ObjectId) (k : Key) : Plan (Segment.lookup r o k) where
  run := fun s => (Segment.readData (state s).heap o k).map (·,s)
  agree := by
    intro s
    simp only [Segment.lookup]
    cases Segment.readData (state s).heap o k <;> rfl

  safe := by
    intro before s t x good h
    obtain ⟨_,_,out⟩ := Option.map_eq_some_iff.mp h
    cases out
    exact good

def newObject (proto : Option ObjectId) : Plan (Segment.newObject r proto) where
  run := fun s =>
    some (⟨s.next⟩, bump (store s ⟨s.next⟩ (ordinaryWithSlots proto [])))
  agree := by
    intro s
    simp only [Option.map_some,unpack,bump_eq,store_eq]
    rfl

  safe := by
    intro before s t x good h
    cases h
    exact (good.store (fun _ callable => by contradiction)).bumped

def enumerated (o : ObjectId) (k : Key) (v : Value) :
    Plan (Segment.enumerated r o k v) where
  run := fun s =>
    match read s o with
    | none => none
    | some c =>
      if c.base.extensible && c.typedArray.isNone && (c.base.own k).isNone then
        match c.flavor with
        | .ordinary => some ((),store s o {c with base := c.base.put k ⟨.data v true,true,true⟩})
        | _ => none
      else none
  agree := by
    intro s
    simp only [Segment.enumerated,show (state s).heap.objects = read s from rfl]
    cases read s o with
    | none => rfl
    | some c =>
      by_cases yes : (c.base.extensible && c.typedArray.isNone && (c.base.own k).isNone) = true
      · cases f : c.flavor <;> simp only [yes,↓reduceIte,f,Option.map_some,unpack,store_eq] <;> rfl
      · simp [yes]

  safe := by
    intro before s t x good h
    dsimp only at h
    split at h <;> try contradiction
    rename_i c found
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact good.store (fun yes => good.1 yes o c found)

def restrict (k : Key) : Plan (restrictedPart r k) where
  run := fun s => (setAccessor s r.functionProto k r.throwTypeError
    (some r.throwTypeError)).map ((),·)
  agree := by
    intro s
    simp only [restrictedPart,← setAccessor_eq]
    cases setAccessor s r.functionProto k r.throwTypeError (some r.throwTypeError) <;> rfl

  safe := by
    intro before s t x good h
    obtain ⟨_,eq,out⟩ := Option.map_eq_some_iff.mp h
    cases out
    exact good.updated eq

def sameObjects (p : Segment r α) (created : Bool)
    (same : ∀ s x t, p.search s = some (x,t) → t.heap.objects = s.heap.objects)
    (frame : ∀ s x t, p.search s = some (x,t) →
      t.heap.modules = s.heap.modules ∧ t.heap.scripts = s.heap.scripts)
    (env : ∀ s x t, p.search s = some (x,t) →
      t.heap.envs r.globalEnv = if created then
        some (.global (.create r.globalObject r.globalObject)) else s.heap.envs r.globalEnv) :
    Plan p where
  run := fun s => (p.search (state s)).map fun (x,t) =>
    (x,{s with base := t.heap,next := t.next, registered := created || s.registered})
  agree := by
    intro s
    dsimp only
    cases h : p.search (state s) with
    | none => rfl
    | some pair =>
      obtain ⟨x,t⟩ := pair
      have eq : read s = t.heap.objects := (same _ _ _ h).symm
      change some (x,State.mk {t.heap with objects := read s} t.next) = some (x,t)
      rw [eq]

  safe := by
    intro before s t x good h
    obtain ⟨⟨_,u⟩,ok,out⟩ := Option.map_eq_some_iff.mp h
    cases out
    have stable := frame _ _ _ ok
    refine ⟨good.1,?_,stable.1.trans good.2.2.1,stable.2.trans good.2.2.2⟩
    change (created || s.registered) = true → u.heap.envs r.globalEnv = _
    rw [env _ _ _ ok]
    cases created
    · exact good.2.1
    · exact fun _ => rfl

def entering : Plan (enter r) := by
  apply sameObjects _ false <;> intro s x t h <;> simp only [enter] at h <;>
    split at h <;> first | contradiction | cases h; simp [entered]

def environment : Plan (globalEnvPart r) := by
  apply sameObjects _ true <;> intro s x t h <;> simp only [globalEnvPart] at h <;>
    split at h <;> first | contradiction | cases h; simp

end Plan

end Ecma262.Runtime.RealmAudit.Index
