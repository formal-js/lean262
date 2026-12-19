module

public import Ecma262.Runtime.InvariantAudit.Raw

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants

/-- A closed world of ordinary objects. Accessors may have both fields
undefined. Actual functions and other objects with user-code callbacks
lie outside this special case. Neither object count nor prototype depth
is bounded. -/
structure Plain (c : Cell) : Prop where
  flavor : c.flavor = .ordinary
  array : c.typedArray = none
  noCall : c.callable = false
  noConstruct : c.constructor = false

def clean (p : Property) : Prop :=
  match p.fields with
  | .accessor g s => g = none ∧ s = none
  | .data .. => True

def Clean (a : Ordinary) := ∀ k p, a.own k = some p → clean p

def PlainHeap (h : Heap) := ∀ o c, h.objects o = some c → Plain c ∧ Clean c.base

def admissible (d : Descriptor) : Prop :=
  match d.fields with
  | .accessor g s => g.getD none = none ∧ s.getD none = none
  | .data .. => True

def valid : Method α → Prop
  | .defineOwn _ d => admissible d
  | _ => True

variable {h h' : Heap} {o : ObjectId} {c : Cell} {a b : Ordinary}
  {k : Key} {p : Property} {d : Descriptor}

theorem uncallable (plain : PlainHeap h) {g : Accessor} (a : callable h g) : g = none := by
  cases g with
  | none => rfl
  | some i =>
    obtain ⟨c,live,yes⟩ := a _ rfl
    rw [(plain _ _ live).1.noCall] at yes
    contradiction

theorem clean_of_populated (plain : PlainHeap h) (f : populated h p) : clean p := by
  unfold clean populated at *
  cases e : p.fields <;> simp_all
  exact ⟨uncallable plain f.1,uncallable plain f.2⟩

theorem clean_populated (h : Heap) (f : clean p) : populated h p := by
  obtain ⟨fields,e,c⟩ := p
  cases fields with
  | data => trivial
  | accessor g s =>
    obtain ⟨rfl,rfl⟩ := (show g = none ∧ s = none from f)
    simp [populated,callable]

theorem valid_of_typed (plain : PlainHeap h) {m : Method α} (f : wellTyped h m) : valid m := by
  cases m <;> try trivial
  case defineOwn key desc =>
    simp only [valid,admissible,wellTyped,descriptorInput] at *
    cases e : desc.fields <;> simp_all
    exact ⟨uncallable plain f.1,uncallable plain f.2⟩

theorem clean_merge (ok : admissible d) (old : clean p) : clean (d.merge p) := by
  obtain ⟨df,de,dc⟩ := d
  obtain ⟨pf,pe,pc⟩ := p
  rcases df with ⟨v,w⟩|⟨v,w⟩ <;> cases v <;> cases w <;> cases pf <;>
    simp_all [admissible,clean,Descriptor.merge,Descriptor.applyFields]

theorem clean_define (base : Clean a) (ok : admissible d) (key : Key) :
    Clean (a.defineOwnProperty key d).2 := by
  intro j p own
  unfold Ordinary.defineOwnProperty at own
  split at own
  · exact base _ _ own
  next q accepted =>
    by_cases eq : j = key
    · subst j
      simp [Ordinary.put] at own
      subst p
      unfold Descriptor.validate at accepted
      split at accepted
      · split at accepted
        · cases accepted
          exact clean_merge ok True.intro
        contradiction
      next old found =>
        split at accepted
        · cases accepted
          exact clean_merge ok (base _ _ found)
        contradiction
    simp [Ordinary.put,eq] at own
    exact base _ _ own

theorem clean_delete (base : Clean a) (key : Key) : Clean (a.delete key).2 := by
  intro j p own
  unfold Ordinary.delete at own
  split at own
  · exact base _ _ own
  split at own
  · simp only [Ordinary.remove] at own
    split at own <;> first | contradiction | exact base _ _ own
  exact base _ _ own

def Route (P : ObjectId → Prop) : Option ObjectId → Prop
  | none => True
  | some t => P t

def Receiver (P : ObjectId → Prop) : Value → Prop
  | .object t => P t
  | _ => True

/-- Only prototypes, object receivers of [[Set]] and new proposed
prototypes need to be in this region. Ordinary data values can refer to
any object, including a function or a proxy outside the region. -/
def Local (P : ObjectId → Prop) : Method α → Prop
  | .setProto p => Route P p
  | .set _ _ recv => Receiver P recv
  | _ => True

def Region (P : ObjectId → Prop) (h : Heap) := ∀ o c, h.objects o = some c →
  P o → Plain c ∧ Clean c.base ∧ Route P c.base.prototype

theorem whole (ok : PlainHeap h) : Region (fun _ => True) h := by
  intro o c f _
  exact ⟨(ok _ _ f).1,(ok _ _ f).2,by cases c.base.prototype <;> trivial⟩

variable {P : ObjectId → Prop}

structure Change (P : ObjectId → Prop) (h h' : Heap) : Prop where
  heap : Region P h'
  outside : ∀ i, ¬ P i → h'.objects i = h.objects i
  objects : ∀ o c, h.objects o = some c → ∃ c', h'.objects o = some c' ∧ Preserves c.base c'.base

theorem Change.refl (ok : Region P h) : Change P h h :=
  ⟨ok,fun _ _ => rfl,fun _ c live => ⟨c,live,.refl _⟩⟩

theorem Change.write (ok : Region P h) (inside : P o) (route : Route P b.prototype) (live : h.objects o = some c) (base : Clean b)
    (pres : Preserves c.base b) : Change P h (h.set o {c with base := b}) := by
  constructor
  · intro j u found mem
    simp only [Heap.set] at found
    split at found
    · cases found
      obtain ⟨plain,_⟩ := ok _ _ live inside
      exact ⟨⟨plain.flavor,plain.array,plain.noCall,plain.noConstruct⟩,base,route⟩
    exact ok _ _ found mem
  · intro i n
    have ne : i ≠ o := fun e => n (e.symm ▸ inside)
    simp [Heap.set,ne]
  intro j u found
  simp only [Heap.set]
  split
  next e => subst j;rw [live] at found;cases found;exact ⟨_,rfl,pres⟩
  exact ⟨_,found,.refl _⟩

theorem Change.ordinary (ok : Region P h) (move : Change P h h') :
    ordinaryTransition h h' := by
  intro t u f _
  obtain ⟨v,g,k⟩ := move.objects _ _ f
  by_cases mem : P t
  · have p := (ok _ _ f mem).1
    have q := (move.heap _ _ g mem).1
    exact ⟨_,g,by simp [family,p.flavor,p.array,q.flavor,q.array],k⟩
  exact ⟨_,(move.outside _ mem).trans f,rfl,.refl _⟩

def Implements (δ : Dispatch) := ∀ {α} (stack : ContextStack) (o : ObjectId) (c : Cell),
  Plain c → ∀ m : Method α, δ.body stack o c m = ordinaryBody o c m

theorem ecma (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) : Implements (ecmaDispatch r opts host sort) := by
  intro α stack o c p m
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,p.flavor,p.array]

theorem base : Implements basic := by
  intro α stack o c p m
  simp [basic,p.flavor]

/-- Facts read directly from the current storage. An inherited access
can execute on another object, including a different receiver. -/
def Answer (h h' : Heap) (o : ObjectId) (c : Cell) : Method α → α → Prop
  | .getProto, p => h' = h ∧ p = c.base.prototype
  | .setProto p, ok => c.base.extensible = false → ok = true → c.base.prototype = p
  | .extensible, b => h' = h ∧ b = c.base.extensible
  | .prevent, b => b = true ∧ ∃ t, h'.objects o = some t ∧ t.base.extensible = false
  | .own k, p => h' = h ∧ p = c.base.own k
  | .defineOwn k d, b => b = (c.base.defineOwnProperty k d).1
  | .delete k, b => b = (c.base.delete k).1
  | .ownKeys, ks => h' = h ∧ ks = c.base.ownPropertyKeys
  | .has k, b => ∀ p, c.base.own k = some p → b = true
  | .get k _, v => ∀ p, c.base.own k = some p →
      v = match p.fields with | .data x _ => x | .accessor .. => .undefined
  | .set k _ _, b => ∀ p, c.base.own k = some p →
      (match p.fields with | .data _ true => True | _ => b = false)
  | .isArray, _ | .protoCycle _, _ => h' = h
  | .call .., _ | .construct .., _ => False

def Result (P : ObjectId → Prop) (h : Heap) (o : ObjectId) (c : Cell) (m : Method α) (h' : Heap) (out : Outcome α) : Prop :=
  Change P h h' ∧ ∃ x, out = .ok x ∧ Answer h h' o c m x

def Ready (P : ObjectId → Prop) (h : Heap) : Command α → Prop
  | .invoke o m => Region P h ∧ P o ∧ valid m ∧ Local P m
  | .write .. => True
  | _ => False

def Response (P : ObjectId → Prop) (h h' : Heap) : Command α → Outcome α → Prop
  | .invoke o m, r => ∃ c, h.objects o = some c ∧ Result P h o c m h' r
  | .write o c, r => h' = h.set o c ∧ r = .ok ()
  | _, _ => True

/-- A continuation may use exactly the postcondition of each internal
operation. Soundness will be proved by induction on actual finite runs,
including the recursive use of these contracts by prototype walks. -/
inductive Cert (P : ObjectId → Prop) (Q : Heap → Outcome α → Prop) : Heap → Program α → Prop where
  | done {h : Heap} (endOK : Q h r) : Cert P Q h (.endWith r)
  | step {h : Heap} {op : Command β} {k : Outcome β → Program α} (ready : Ready P h op)
      (next : ∀ h' out, Response P h h' op out → Cert P Q h' (k out)) :
      Cert P Q h (.step op k)

end Ecma262.Runtime.InvariantAudit
