module

public import Ecma262.Runtime.ArrayIteration.Products
public import Ecma262.Runtime.RegExpExecAudit

@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- A recipe only records fresh object identities and concrete changes
to cells. It has no commands, hidden invocations, errors or dispatch. -/
def Recipe (α : Type) := Heap → Heap → α → Prop

instance : CoeFun (Recipe α) (fun _ => Heap → Heap → α → Prop) := ⟨fun r => r⟩

def immediate (x : α) : Recipe α := fun h f a => f = h ∧ a = x
def thenDo (p : Recipe α) (k : α → Recipe β) : Recipe β :=
  fun h f b => ∃ m a, p h m a ∧ k a m f b

def fresh (c : Cell) : Recipe ObjectId := fun h f id => h.objects id = none ∧ f = h.set id c
def store (o : ObjectId) (k : Key) (v : Value) : Recipe Unit :=
  fun h f _ => ∃ c, h.objects o = some c ∧ f = h.set o (put c k v)
def decimalKey (i : Nat) : Recipe Key :=
  fun h f k => f = h ∧ Ordinary.arrayIndex k = some i

/-- Unbounded supply of fresh identifiers. Holds for any finite heap.
Not needed for equivalence, only for existence of an execution. -/
structure Room (h : Heap) : Prop where
  next : ∀ b, ∃ a : ObjectId, b ≤ a.id ∧ h.objects a = none

theorem Room.bounded (b : Nat) (ok : ∀ a : ObjectId, b ≤ a.id → h.objects a = none) : Room h :=
  ⟨fun n => ⟨⟨max b n⟩,Nat.le_max_right _ _,ok _ (Nat.le_max_left _ _)⟩⟩

theorem Room.write (space : Room h) (a : ObjectId) (c : Cell) : Room (h.set a c) := by
  constructor
  intro n
  obtain ⟨o,gt,free⟩ := space.next (max n (a.id + 1))
  have sep : o ≠ a := by rintro rfl;omega
  exact ⟨o,by omega,(Heap.get_other _ _ _ _ sep).trans free⟩

/-- Full normal and abrupt equivalence, with a derived invariant for
the continuation. In particular, a program proved this way admits no
exceptional execution. -/
structure Sim (δ : Dispatch) (h : Heap) (p : Program α) (spec : Recipe α)
    (post : Heap → α → Prop) : Prop where
  iff : ∀ f out, Runs δ h p f out ↔ ∃ x, spec h f x ∧ out = .ok x
  holds : ∀ f x, spec h f x → post f x
  exists_run : Room h → ∃ f x, spec h f x ∧ Room f

variable {p : Program α} {spec : Recipe α} {Q : Heap → α → Prop} {R : Heap → β → Prop}

theorem Sim.done {x : α} (ok : Q h x) : Sim δ h (.done x) (immediate x) Q := by
  refine ⟨fun f out => ?_,?_,fun space => ⟨_,_,⟨rfl,rfl⟩,space⟩⟩
  · rw [Program.done,ArrayInstances.done_iff]
    simp [immediate,and_assoc]
  · rintro _ _ ⟨rfl,rfl⟩
    exact ok

theorem Sim.bind {k : α → Program β} {l : α → Recipe β} (a : Sim δ h p spec Q)
    (b : ∀ m x, Q m x → Sim δ m (k x) (l x) R) :
    Sim δ h (Program.bind p k) (thenDo spec l) R := by
  constructor
  · intro f out
    rw [Conventions.steps_iff]
    constructor
    · rintro ⟨m,x,one,two⟩
      obtain ⟨x,ok,rfl⟩ := (a.iff _ _).mp one
      obtain ⟨y,rest,eq⟩ := ((b m x (a.holds m x ok)).iff _ _).mp two
      exact ⟨_,⟨m,x,ok,rest⟩,eq⟩
    · rintro ⟨y,⟨m,x,ok,rest⟩,eq⟩
      exact ⟨_,_,(a.iff _ _).mpr ⟨_,ok,rfl⟩,((b m x (a.holds m x ok)).iff _ _).mpr ⟨_,rest,eq⟩⟩
  · rintro f y ⟨m,x,ok,rest⟩
    exact (b m x (a.holds m x ok)).holds _ _ rest

  · intro space
    obtain ⟨m,x,ok,more⟩ := a.exists_run space
    obtain ⟨f,y,next,last⟩ := (b m x (a.holds m x ok)).exists_run more
    exact ⟨f,y,⟨m,x,ok,next⟩,last⟩

theorem Sim.weaken {S : Heap → α → Prop} (a : Sim δ h p spec Q)
    (map : ∀ m x, Q m x → S m x) : Sim δ h p spec S :=
  ⟨a.iff,(fun m x ok => map m x (a.holds m x ok)),a.exists_run⟩

theorem Sim.exact {x : α} (a : Exact δ h p mid x)
    (law : ∀ f y, spec h f y ↔ f = mid ∧ y = x) (ok : Q mid x) (space : Room h → Room mid) :
    Sim δ h p spec Q := by
  constructor
  · intro f out
    rw [a]
    simp [law,and_assoc]
  · intro f y step
    obtain ⟨rfl,rfl⟩ := (law _ _).mp step
    exact ok

  · exact fun available => ⟨_,_,(law _ _).mpr ⟨rfl,rfl⟩,space available⟩

def Keeps (h f : Heap) := ∀ {o c}, h.objects o = some c → f.objects o = some c

theorem Keeps.refl : Keeps h h := fun live => live
theorem Keeps.trans (a : Keeps root h) (b : Keeps h f) : Keeps root f := fun live => b (a live)

theorem Keeps.update (ok : Keeps root h) (free : root.objects obj = none) (c : Cell) :
    Keeps root (h.set obj c) := by
  intro i b live
  have diff : i ≠ obj := by rintro rfl;rw [live] at free; contradiction
  exact (Heap.get_other _ _ _ _ diff).trans (ok live)

structure Dict (c : Cell) : Prop where
  plain : c.flavor = .ordinary
  untyped : c.typedArray = none
  proto : c.base.prototype = none
  ext : c.base.extensible = true
  values : ∀ k p, c.base.own k = some p → ∃ v, p = data v

def blank : Cell := {base := Ordinary.create none}

theorem Dict.new : Dict blank := ⟨rfl,rfl,rfl,rfl,by intros;contradiction⟩

theorem Dict.write (dict : Dict c) : Dict (put c k v) := by
  refine ⟨dict.plain,dict.untyped,dict.proto,dict.ext,?_⟩
  intro l p own
  by_cases eq : l = k
  · subst l; exact ⟨v,by simpa [put,Ordinary.put,eq_comm] using own⟩
  · exact dict.values _ _ (by simpa [put,Ordinary.put,eq] using own)

theorem Dict.exact (ordinary : OrdinaryMethods δ) (live : h.objects obj = some c) (dict : Dict c) :
    Exact δ h (createDataPropertyOrThrow obj k v) (h.set obj (put c k v)) () := by
  have valid : Descriptor.validate c.base.extensible (dataDescriptor v) (c.base.own k) = some (data v) := by
    cases here : c.base.own k with
    | none => rw [dict.ext];rfl
    | some p => obtain ⟨_,rfl⟩ := dict.values k p here; rfl
  apply Exact.define
  intro f out
  have atKey := ordinary h.contexts obj c (.defineOwn k (dataDescriptor v)) dict.plain dict.untyped
  simp only [ordinaryBody,Ordinary.defineOwnProperty,valid] at atKey
  rw [StringInstances.invoke_iff live atKey]
  exact ArrayInstances.write_iff live _ true

theorem Sim.store (live : h.objects obj = some c)
    (a : Exact δ h (createDataPropertyOrThrow obj k v) (h.set obj (put c k v)) ())
    {post : Heap → Unit → Prop} (ok : post (h.set obj (put c k v)) ()) :
    Sim δ h (createDataPropertyOrThrow obj k v) (RegExpResultsAudit.store obj k v) post := by
  apply Sim.exact a _ ok (fun space => space.write _ _)
  intro f y
  cases y
  simp [RegExpResultsAudit.store,live]

theorem Sim.decimal (δ : Dispatch) (h : Heap) (bound : i < 2^32-1) :
    Sim δ h (indexKey i) (decimalKey i) (fun m k => m = h ∧ Ordinary.arrayIndex k = some i) := by
  obtain ⟨k,idx,render⟩ := TemplateAudit.key_at δ h bound
  apply Sim.exact render _ ⟨rfl,idx⟩ (fun space => space)
  intro f l
  exact and_congr_right fun _ => ⟨fun i => ArrayInstances.index_unique i idx,fun eq => eq.symm ▸ idx⟩

theorem assoc {p : Recipe α} {k : α → Recipe β} {l : β → Recipe γ} :
    thenDo (thenDo p k) l = thenDo p (fun x => thenDo (k x) l) := by
  funext h f y
  exact propext ⟨fun ⟨m,b,⟨u,a,left,right⟩,last⟩ => ⟨u,a,left,m,b,right,last⟩,
    fun ⟨u,a,left,m,b,right,last⟩ => ⟨m,b,⟨u,a,left,right⟩,last⟩⟩

theorem left (x : α) (k : α → Recipe β) : thenDo (immediate x) k = k x := by
  funext h f y
  simp [thenDo,immediate,and_assoc]

theorem Sim.chain {q : Program β} {l : Recipe β} (a : Sim δ h p spec Q)
    (b : ∀ m x, Q m x → Sim δ m q l R) :
    Sim δ h (Program.bind p (fun _ => q)) (thenDo spec (fun _ => l)) R :=
  a.bind b

end Ecma262.Runtime.RegExpResultsAudit
