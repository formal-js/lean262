module

public import Ecma262.Runtime.IteratorTransformAudit.Filter

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open ArgumentAudit (stepValue)
open CollectionAbrupt (Prefix)
open IteratorVisitAudit (counter counter_succ)
open ArrayFrom (guarded guarded_ok)
open LazyFn (Yield)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Source indices increase only when the inner reports done. No number
of inner yields by itself can advance the index. -/
abbrev Cursor := Nat × Option IteratorRecord

def Cursor.machine (s : Cursor) : Inner := (counter s.1,s.2)

def progress (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value) (h : Heap) :
    Cursor → Heap → Cursor → Prop
  | (i,none),f,(j,some next) => j = i ∧
    ∃ mid item reply, tested δ r it fn i h mid item reply ∧ flatten δ r reply mid f (.ok next)
  | (i,some inner),f,(j,none) => j = i+1 ∧ stepValue δ r inner h f (.ok none)
  | _,_,_ => False

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {fn x : Value}
    {i : Nat} {h f : Heap} {state : LazyState} {err : Abrupt}
    {active : Option IteratorRecord}

private theorem next (s : Cursor) (h f : Heap) (q : Inner) :
    expand δ r it fn (Cursor.machine s) h f (.ok (.inl q)) ↔
      ∃ t, progress δ r it fn h s f t ∧ q = Cursor.machine t := by
  rcases s with ⟨i,_|inner⟩
  · rw [Cursor.machine,expand,followed_ok]
    constructor
    · rintro ⟨_,_|v,got,rest⟩
      · cases rest.2
      · obtain ⟨_,reply,call,opened⟩ := followed_ok.mp rest
        obtain ⟨_,next,read,rfl,eq⟩ := followed_ok.mp opened
        cases eq
        exact ⟨(i,some next),⟨rfl,_,_,_,⟨_,got,guarded_ok.mp call⟩,guarded_ok.mp read⟩,rfl⟩
    · rintro ⟨⟨j,_|inner⟩,work,rfl⟩
      · exact False.elim work
      · obtain ⟨rfl,mid,v,reply,⟨_,got,call⟩,read⟩ := work
        exact ⟨_,some v,got,.inl ⟨_,reply,guarded_ok.mpr call,.inl ⟨_,_,guarded_ok.mpr read,rfl,rfl⟩⟩⟩
  · rw [Cursor.machine,expand,followed_ok]
    constructor
    · rintro ⟨_,_|v,read,rest⟩
      · obtain ⟨rfl,eq⟩ := rest
        cases eq
        exact ⟨(i+1,none),⟨rfl,guarded_ok.mp read⟩,by rw [counter_succ]; rfl⟩
      · cases rest.2
    · rintro ⟨⟨j,_|next⟩,work,rfl⟩
      · obtain ⟨rfl,done⟩ := work
        exact ⟨_,none,guarded_ok.mpr done,rfl,by simp [Cursor.machine,counter_succ]⟩
      · exact False.elim work

theorem flat_trace {out : Outcome Yield} :
    Runs δ h (lazyStep r (.flatMap it fn (counter i) active)) f out ↔
      ∃ mid t, Prefix (progress δ r it fn) h (i,active) mid t ∧
        exit (expand δ r it fn) (Cursor.machine t) mid f out := by
  change run _ _ _ _ _ ↔ _
  rw [run_flatMap]
  exact trace (s := (i,active)) next

private theorem emitted {t : Cursor} :
    exit (expand δ r it fn) (Cursor.machine t) h f (.ok (some (x,state))) ↔
    ∃ inner, t.2 = some inner ∧ stepValue δ r inner h f (.ok (some x)) ∧
      state = .flatMap it fn (counter t.1) (some inner) := by
  change expand _ _ _ _ _ _ _ (.ok (.inr _)) ↔ _
  rcases t with ⟨j,_|inner⟩
  · rw [Cursor.machine,expand,followed_ok]
    constructor
    · rintro ⟨_,_|v,_,rest⟩
      · cases rest.2
      · obtain ⟨_,_,_,op⟩ := followed_ok.mp rest
        obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp op; cases eq
    · rintro ⟨_,eq,_⟩; cases eq
  · rw [Cursor.machine,expand,followed_ok]
    constructor
    · rintro ⟨_,_|v,read,rest⟩
      · cases rest.2
      · obtain ⟨rfl,eq⟩ := rest; cases eq
        exact ⟨_,rfl,guarded_ok.mp read,rfl⟩
    · rintro ⟨_,eq,read,rfl⟩; cases eq
      exact ⟨_,some x,guarded_ok.mpr read,rfl,rfl⟩

theorem flat_yield :
    Runs δ h (lazyStep r (.flatMap it fn (counter i) active)) f (.ok (some (x,state))) ↔
      ∃ mid t, Prefix (progress δ r it fn) h (i,active) mid t ∧
        ∃ inner, t.2 = some inner ∧ stepValue δ r inner mid f (.ok (some x)) ∧
          state = .flatMap it fn (counter t.1) (some inner) := by
  simp only [flat_trace,emitted]

private theorem finished {t : Cursor} :
    exit (expand δ r it fn) (Cursor.machine t) h f (.ok none) ↔
      t.2 = none ∧ stepValue δ r it h f (.ok none) := by
  change expand _ _ _ _ _ _ _ (.ok (.inr _)) ↔ _
  rcases t with ⟨j,_|inner⟩
  · rw [Cursor.machine,expand,followed_ok]
    constructor
    · rintro ⟨_,_|v,got,rest⟩
      · obtain ⟨rfl,_⟩ := rest; exact ⟨rfl,got⟩
      · obtain ⟨_,_,_,op⟩ := followed_ok.mp rest
        obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp op; cases eq
    · exact fun got => ⟨_,none,got.2,rfl,rfl⟩
  · rw [Cursor.machine,expand,followed_ok]
    constructor
    · rintro ⟨_,_|v,read,rest⟩ <;> cases rest.2
    · rintro ⟨eq,_⟩; cases eq

theorem flat_exhausted :
    Runs δ h (lazyStep r (.flatMap it fn (counter i) active)) f (.ok none) ↔
      ∃ mid t, Prefix (progress δ r it fn) h (i,active) mid t ∧
        t.2 = none ∧ stepValue δ r it mid f (.ok none) := by
  simp only [flat_trace,finished]

def flatFailure (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value)
    (t : Cursor) (h f : Heap) (err : Abrupt) : Prop :=
  match t.2 with
  | none => failed δ r it fn t.1 h f err ∨ ∃ mid v mapped,
    tested δ r it fn t.1 h mid v mapped ∧ guarded δ r it (flatten δ r mapped) mid f (.error err)
  | some inner => guarded δ r it (stepValue δ r inner) h f (.error err)

private theorem fault {t : Cursor} :
    exit (expand δ r it fn) (Cursor.machine t) h f (.error err) ↔
      flatFailure δ r it fn t h f err := by
  change expand _ _ _ _ _ _ _ (.error _) ↔ _
  rcases t with ⟨j,_|inner⟩
  · rw [Cursor.machine,expand,followed_error,flatFailure]
    constructor
    · rintro (bad|⟨_,_|v,got,rest⟩)
      · exact .inl (.inl bad)
      · cases rest.2
      · rcases followed_error.mp rest with bad | ⟨_,reply,call,op⟩
        · exact .inl (.inr ⟨_,_,got,bad⟩)
        · rcases followed_error.mp op with bad | ⟨_,_,_,_,eq⟩
          · exact .inr ⟨_,_,_,⟨_,got,guarded_ok.mp call⟩,bad⟩
          · contradiction
    · rintro ((bad|⟨_,v,got,bad⟩)|⟨_,v,reply,⟨_,got,call⟩,bad⟩)
      · exact .inl bad
      · exact .inr ⟨_,some v,got,.inr ⟨_,bad,rfl⟩⟩
      · exact .inr ⟨_,some v,got,.inl ⟨_,reply,guarded_ok.mpr call,.inr ⟨_,bad,rfl⟩⟩⟩
  · rw [Cursor.machine,expand,followed_error,flatFailure]
    constructor
    · rintro (bad|⟨_,_|v,_,rest⟩)
      · exact bad
      all_goals cases rest.2
    · exact Or.inl

theorem flat_error :
    Runs δ h (lazyStep r (.flatMap it fn (counter i) active)) f (.error err) ↔
      ∃ mid t, Prefix (progress δ r it fn) h (i,active) mid t ∧
        flatFailure δ r it fn t mid f err := by
  simp only [flat_trace,fault]

end Ecma262.Runtime.IteratorTransformAudit
