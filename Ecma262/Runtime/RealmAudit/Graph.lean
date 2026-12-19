module

public import Ecma262.Runtime.RealmAudit.Functions

@[expose] public section

namespace Ecma262.Runtime.RealmAudit
open StandardObjects

set_option maxRecDepth 8192

/-- In the default non-browser mode, two legacy functions and the
extra anonymous functions for the Annex B prototype methods are absent. -/
def live (r : Realm) (o : ObjectId) : Bool :=
  covered o && o.id != 0 &&
  (r.browser || (o.id != 127 && o.id != 128 && o.id < 1471))

theorem live_mem {r : Realm} {o : ObjectId} (h : live r o = true) : o ∈ addresses :=
  within (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

def edges (r : Realm) (p : Property) : Bool :=
  match p.fields with
  | .data (.object v) _ => live r v
  | .data _ _ => true
  | .accessor g s => g.all (live r) && s.all (live r)

def flags (a : Attributes) (p : Property) : Bool :=
  match p.fields with
  | .data _ w => decide (w = a.writable ∧ p.enumerable = a.enumerable ∧
      p.configurable = a.configurable)
  | .accessor _ _ => decide (p.enumerable = false ∧ p.configurable = true)

theorem flags_sound {a : Attributes} {p : Property} (ok : flags a p = true) :
    match p.fields with
    | .data value _ => p = a.data value
    | .accessor _ _ => p.enumerable = false ∧ p.configurable = true := by
  obtain ⟨f,e,c⟩ := p
  cases f <;> simp [flags,Attributes.data] at ok ⊢ <;> exact ok

def kind (direct : Nat) (o : ObjectId) (c : Cell) : Bool :=
  if direct.testBit o.id then
    match c.flavor with
    | .builtin code => decide (c.initialName.isSome = true ∧ c.callable = true ∧
        c.constructor = (code.constructible || explicitConstructor code))
    | _ => false
  else decide (c.callable = false ∧ c.constructor = false)

variable {r : Realm} {h : Heap} {opts : Options} {o : ObjectId} {c : Cell}

theorem kind_sound (xs : List ObjectId) (owning : Owned r h addresses)
    (alive : live r o = true) (atO : h.objects o = some c)
    (ok : kind (identities xs).1 o c = true) :
    if xs.contains o then ∃ async, BuiltinSlots r c async
    else c.callable = false ∧ c.constructor = false := by
  unfold kind at ok
  simp only [member] at ok
  simp only [List.contains_iff_mem]
  split at ok
  · rename_i mem
    rw [ite_eq_left mem]
    split at ok <;> try contradiction
    rename_i op code
    have t := of_decide_eq_true ok
    refine ⟨asynchronous op,owning o (live_mem alive) c atO t.2.1,t.1,t.2.1,?_⟩
    rw [code]
    exact ⟨rfl,t.2.2⟩
  · rename_i neg
    rw [ite_eq_right neg]
    exact of_decide_eq_true ok

def cellTest (r : Realm) (h : Heap) (direct : Nat) (o : ObjectId) (c : Cell) : Bool :=
  kind direct o c &&
  decide (c.base.extensible = decide (o ≠ r.throwTypeError)) &&
  c.base.prototype.all (live r) &&
  (c.callable || decide (c.base.prototype = if own h r.arrayProto (.sym r.unscopablesSymbol) =
    some (readOnly.data (.object o)) then none else parentOf r o)) &&
  c.base.order.all fun k =>
    (c.base.own k).all fun p => edges r p && flags (dataAttributes r h o c k) p

def graphTest (r : Realm) (h : Heap) (opts : Options) : Bool :=
  let direct := (identities (directFunctions r h opts)).1
  Intrinsic.all.all (fun i => live r (i.get r)) &&
  addresses.all fun o => !live r o || (h.objects o).any (cellTest r h direct o)

theorem listed (i : Intrinsic) : i ∈ Intrinsic.all := by
  cases i <;> decide

def Audited (r : Realm) (h : Heap) (opts : Options) (o : ObjectId) (c : Cell) : Prop :=
  kind (identities (directFunctions r h opts)).1 o c = true ∧
  Defaults r h o c ∧
  (∀ p, c.base.prototype = some p → live r p = true) ∧
  (c.callable = false → c.base.prototype = if own h r.arrayProto (.sym r.unscopablesSymbol) =
    some (readOnly.data (.object o)) then none else parentOf r o) ∧
  ∀ k p, c.base.own k = some p → edges r p = true

theorem audited (ok : graphTest r h opts = true) (alive : live r o = true) :
    ∃ c, h.objects o = some c ∧ Audited r h opts o c := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 o (live_mem alive)
  cases atO : h.objects o with
  | none => simp [alive,atO] at row
  | some c =>
    simp only [alive,Bool.not_true,Bool.false_or,atO,Option.any_some,cellTest,
      Bool.and_eq_true_iff,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at row
    rcases row with ⟨⟨⟨⟨k,e⟩,p⟩,parent⟩,props⟩
    have checked (key : Key) (q : Property) (atKey : c.base.own key = some q) :
        edges r q = true ∧ flags (dataAttributes r h o c key) q = true := by
      have check := props key ((c.base.domain key).mpr (by simp [atKey]))
      simpa only [atKey,Option.all_some,Bool.and_eq_true_iff] using check
    refine ⟨c,rfl,k,⟨e,fun key q eq => flags_sound (checked key q eq).2⟩,
      ?_,?_,fun key q eq => (checked key q eq).1⟩
    · intro v edge
      simpa only [edge,Option.all_some] using p
    · intro nonFn
      exact parent.resolve_left (by simp [nonFn])

theorem edge_live {k : Key} {p : Property} (ok : graphTest r h opts = true)
    (alive : live r o = true) (edge : own h o k = some p) :
    edges r p = true := by
  obtain ⟨c,atO,passed⟩ := audited ok alive
  exact passed.2.2.2.2 k p (by simpa [own,atO] using edge)

/-- Inductive closure across every kind of property edge. This also
covers cycles such as constructor/prototype without a depth cut-off. -/
theorem reached (ok : graphTest r h opts = true)
    (path : Initial r h o) : live r o = true := by
  induction path with
  | root i => exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 i (listed i)
  | proto _ atO parent alive =>
    obtain ⟨c,found,passed⟩ := audited ok alive
    rw [atO] at found
    cases found
    exact passed.2.2.1 _ parent
  | data _ edge alive =>
    obtain ⟨_,_,_,eq⟩ := edge
    exact edge_live ok alive eq
  | getter _ edge alive => exact (Bool.and_eq_true_iff.mp (edge_live ok alive edge)).1
  | setter _ edge alive => exact (Bool.and_eq_true_iff.mp (edge_live ok alive edge)).2

theorem checked (ok : graphTest r h opts = true)
    (path : Initial r h o) (found : h.objects o = some c) :
    Audited r h opts o c := by
  obtain ⟨d,atD,test⟩ := audited ok (reached ok path)
  rw [found] at atD
  cases atD
  exact test

theorem present (ok : graphTest r h opts = true)
    (path : Initial r h o) : (h.objects o).isSome = true := by
  obtain ⟨_,atO,_⟩ := audited ok (reached ok path)
  simp [atO]

end Ecma262.Runtime.RealmAudit
