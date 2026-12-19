module

public import Ecma262.Runtime.Sharing.Example

@[expose] public section

namespace Ecma262.Runtime.Sharing.Example
open Memory

inductive Occurrence where
  | zero | written | send | receive | observed
  deriving DecidableEq
open Occurrence

def rank : Occurrence → Nat
  | zero => 0 | written => 1 | send => 2 | receive => 3 | observed => 4

def event : Occurrence → Event
  | zero => init.event
  | written => store.event
  | observed => load.event
  | send | receive => .host

def owner : Occurrence → Nat
  | zero | written | send => 0
  | receive | observed => 1

def index : Occurrence → Nat
  | zero | receive => 0
  | written | observed => 1
  | send => 2

def x : Execution Occurrence where
  event := event
  agent := owner
  index := index
  unique := by intro a b; cases a <;> cases b <;> simp [owner,index]
  initial := by
    intro a i less
    cases a <;> simp [index] at less
    · exact ⟨zero,rfl,less.symm⟩
    · match i with
      | 0 => exact ⟨zero,rfl,rfl⟩
      | 1 => exact ⟨written,rfl,rfl⟩
      | _+2 => omega
    · exact ⟨receive,rfl,less.symm⟩
  agentSync := fun _ _ => False
  syncTypes := by simp
  hostSync := fun a b => a = send ∧ b = receive
  sources := fun e => if e = observed then [written] else []
  chosen := fun e => if e = observed then [1] else []

theorem noSC (a : Occurrence) : ¬(x.event a).sc := by cases a <;> exact id

theorem edge_lt {a b} (step : x.edge a b) : rank a < rank b := by
  rcases step with ao|(⟨_,sc,_⟩|rest)|rest
  · cases a <;> cases b <;> simp [Execution.agentOrder,x,index,owner,rank] at *
  · exact False.elim (noSC b sc)
  · rcases rest with bad|⟨rfl,rfl⟩
    · contradiction
    · decide
  · obtain ⟨init,_,_,l,r,overlap⟩ := rest
    cases a <;> try contradiction
    cases b <;> try decide
    cases l; cases r
    exact False.elim (overlap.2.1 rfl)

theorem hb_lt {a b} (h : x.hb a b) : rank a < rank b := by
  induction h with
  | edge step => exact edge_lt step
  | trans _ _ ab bc => exact Nat.lt_trans ab bc

theorem reads {e} (h : (x.event e).reads) : e = observed := by
  cases e <;> first | rfl | contradiction

theorem writes {e} (h : (x.event e).writes) : rank e ≤ 1 := by
  cases e <;> first | decide | contradiction

theorem host : x.hostSpecific := by
  intro a b sync
  change a = send ∧ b = receive at sync
  obtain ⟨rfl,rfl⟩ := sync
  exact ⟨rfl,rfl⟩

theorem validHost : x.validHost := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a h
    change a = send ∧ a = receive at h
    obtain ⟨rfl,bad⟩ := h
    contradiction
  · rintro a b c ⟨_,rfl⟩ ⟨bad,_⟩
    contradiction
  · intro a b h
    obtain ⟨p,q⟩ := host a b h
    simp [Execution.hostSet,Execution.shared,p,q,Event.region]
  · have aux {a b} (h : Path (fun i j => x.hostSync i j ∨ x.agentOrder i j) a b) :
        rank a < rank b := by
      induction h with
      | edge step =>
        rcases step with sync | ao
        · exact edge_lt (.inr (.inl (.inr (.inr sync))))
        · exact edge_lt (.inl ao)
      | trans _ _ ab bc => exact Nat.lt_trans ab bc
    exact fun a h => Nat.lt_irrefl _ (aux h)

theorem from_write {a w} (h : x.readsFrom a w) : a = observed ∧ w = written := by
  have eq := reads h.1
  subst a
  exact ⟨rfl,List.mem_singleton.mp h.2.1⟩

theorem valid : x.Valid where
  sourcesOk := by
    intro a r hr eq
    cases reads hr
    change some region = some r at eq
    cases eq
    refine ⟨rfl,by decide,?_⟩
    intro i w source
    change [written][i]? = some w at source
    cases i <;> simp at source
    subst w
    exact ⟨trivial,region,rfl,by unfold Region.contains; decide⟩
  hostOk := validHost
  order := ⟨fun _ h => Nat.lt_irrefl _ (hb_lt h),fun _ _ _ => Path.trans⟩
  chosenOk := by
    intro a hr
    cases reads hr
    exact ⟨hr,region,rfl,.write (w := written) (order := .unordered) (r := region)
      (tear := true) (bytes := [1]) rfl rfl .nil⟩
  coherence := by
    intro a r i w hr range source
    cases reads hr
    change [written][i]? = some w at source
    cases i <;> simp at source
    subst w
    refine ⟨fun h => (by decide : ¬ rank observed < rank written) (hb_lt h),?_⟩
    rintro ⟨v,_,hw,_,_,prior,_⟩
    exact Nat.not_lt.mpr (writes hw) (hb_lt prior)
  tear := fun _ _ _ _ hw _ _ _ _ hv => (from_write hw).2.trans (from_write hv).2.symm
  sequential := by
    refine ⟨fun a b => rank a < rank b,⟨⟨fun _ => Nat.lt_irrefl _,fun _ _ _ => Nat.lt_trans⟩,
      ?_⟩,fun _ _ => hb_lt,?_,?_⟩
    · intro a b neq
      cases a <;> cases b <;> first | decide | contradiction
    · rintro _ _ _ ⟨v,_,sc,_⟩
      exact noSC v sc
    · exact fun w _ sc => False.elim (noSC w sc)

theorem generated (δ : Dispatch) (r s : Realm) (owns : s.agentSignifier = 1) :
    Generated x (logs (pair δ r s owns)) where
  emitted := by
    intro a i m eq
    match a with
    | 0 =>
      change [init,store,⟨.host,[]⟩][i]? = some m at eq
      match i with
      | 0 => cases eq; exact ⟨zero,rfl,rfl,rfl,fun h => False.elim h⟩
      | 1 => cases eq; exact ⟨written,rfl,rfl,rfl,fun h => False.elim h⟩
      | 2 => cases eq; exact ⟨send,rfl,rfl,rfl,fun h => False.elim h⟩
      | _+3 => simp at eq
    | 1 =>
      change [⟨.host,[]⟩,load][i]? = some m at eq
      match i with
      | 0 => cases eq; exact ⟨receive,rfl,rfl,rfl,fun h => False.elim h⟩
      | 1 => cases eq; exact ⟨observed,rfl,rfl,rfl,fun _ => rfl⟩
      | _+2 => simp at eq
    | _+2 => simp [logs,marks,pair] at eq
  covered := by
    intro e
    cases e
    · exact ⟨init,rfl,rfl,fun h => False.elim h⟩
    · exact ⟨store,rfl,rfl,fun h => False.elim h⟩
    · exact ⟨⟨.host,[]⟩,rfl,rfl,fun h => False.elim h⟩
    · exact ⟨⟨.host,[]⟩,rfl,rfl,fun h => False.elim h⟩
    · exact ⟨load,rfl,rfl,fun _ => rfl⟩

variable {δ : Dispatch} {r s : Realm} {owns : s.agentSignifier = 1}

theorem cases_pair (eq : pair δ r s owns a = some p) :
    (a = 0 ∧ p = sender δ r) ∨ (a = 1 ∧ p = recipient δ s owns) := by
  match a with
  | 0 => exact .inl ⟨rfl,(Option.some.inj eq).symm⟩
  | 1 => exact .inr ⟨rfl,(Option.some.inj eq).symm⟩
  | _+2 => contradiction

theorem creator (eq : pair δ r s owns a = some p) (made : p.made i) : a = 0 := by
  rcases cases_pair eq with h|⟨_,rfl⟩
  · exact h.1
  rcases made with bad|⟨empty,full⟩
  · contradiction
  change ((received s).sharedBlocks i).isSome = true at full
  rw [empty] at full
  contradiction

theorem capacity (eq : pair δ r s owns a = some p) (i : Nat) :
    p.finish.sharedBlocks i = if i = 0 then some 1 else none := by
  rcases cases_pair eq with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases i <;> rfl

theorem joint (δ : Dispatch) (r s : Realm) (owns : s.agentSignifier = 1) :
    Sharing.Valid x (pair δ r s owns) where
  emitted := generated δ r s owns
  memory := valid
  host := host
  owners := by
    intro a p eq
    rcases cases_pair eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  uniqueCreator := fun _ _ _ _ _ eq eq' ha hb => (creator eq ha).trans (creator eq' hb).symm
  capacities := by
    intro a b p q i n k ha hb h k'
    rw [capacity ha] at h
    rw [capacity hb] at k'
    exact Option.some.inj (h.symm.trans k')
  bounds := by
    intro e dest value
    cases e <;> try contradiction
    all_goals change some region = some dest at value; cases value
    · exact ⟨sender δ r,1,rfl,rfl,by decide⟩
    · exact ⟨sender δ r,1,rfl,rfl,by decide⟩
    · exact ⟨recipient δ s owns,1,rfl,rfl,by decide⟩
  growth := by
    obtain ⟨mo,legal⟩ := valid.sequential
    refine ⟨mo,legal,?_⟩
    intro a p eq call mem
    rcases cases_pair eq with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases mem
  delivery := by
    intro e msg atE
    cases e <;> simp [At,x,owner,index,marks,pair,sender,recipient] at atE
    subst msg
    exact ⟨send,rfl,rfl,rfl⟩

end Ecma262.Runtime.Sharing.Example
