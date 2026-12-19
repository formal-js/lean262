module

public import Ecma262.Runtime.RegExpReplaceAudit
public import Ecma262.Runtime.PromiseAudit.Species
public import Ecma262.Runtime.StringAudit.Order

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit
open ReferenceRecords RegExpReplaceAudit OperatorsAudit
open SubstitutionAudit (str)
open RegExpSymbolFn (fullUnicode readIndex)
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

def slots (matcher : ObjectId) (s flags : JSString) : RegExpIterator :=
  ⟨matcher,s,flags.val.contains 103,fullUnicode flags,false⟩

def iterator (r : Realm) (it : RegExpIterator) : Cell :=
  {base := Ordinary.create (some r.regExpStringIteratorProto),regExpIterator := some it}

theorem properties (r : Realm) (matcher : ObjectId) (s flags : JSString) :
    let it := slots matcher s flags
    let c := iterator r it
    c.flavor = .ordinary ∧ c.base.prototype = some r.regExpStringIteratorProto ∧
    c.base.extensible = true ∧ c.base.order = [] ∧ c.regExpIterator = some it ∧
    it.matcher = matcher ∧ it.string = s ∧ it.done = false ∧
    (it.global = true ↔ 103 ∈ flags.val) ∧
    (it.fullUnicode = true ↔ 117 ∈ flags.val ∨ 118 ∈ flags.val) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩ <;>
    simp only [slots,fullUnicode,List.contains_iff_mem,Bool.or_eq_true]

variable {δ : Dispatch} {r : Realm} {recv arg : Value} {s flags : JSString}
    {obj matcher : ObjectId} {h f : Heap} {out : Outcome Value}

theorem create {global unicode : Bool} :
    run δ (createRegExpStringIterator r matcher s global unicode) =
      allocate (iterator r ⟨matcher,s,global,unicode,false⟩) := run_alloc _

def fresh (r : Realm) (it : RegExpIterator) : Effect Value := fun h f out =>
  ∃ i, h.objects i = none ∧ f = h.set i (iterator r it) ∧ out = .ok (.object i)

theorem allocate_fresh (r : Realm) (it : RegExpIterator) :
    followed (allocate (iterator r it)) (fun i => success (Value.object i)) = fresh r it := by
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,_,⟨_,free,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,free,rfl,rfl⟩
  · rintro ⟨i,free,rfl,rfl⟩
    exact .inl ⟨_,i,⟨_,free,rfl,rfl⟩,rfl,rfl⟩

/-- The original receiver provides lastIndex only after the species
constructor returns. The setter acts on its result, which can be
the original receiver or any other object. -/
def copyIndex (δ : Dispatch) (r : Realm) (obj matcher : ObjectId)
    (s flags : JSString) : Effect Value :=
  followed (readLength δ r obj (key "lastIndex")) fun i =>
  followed (writeIndex δ matcher (.ofInt i)) fun _ =>
  fresh r (slots matcher s flags)

def start (δ : Dispatch) (r : Realm) (recv arg : Value) : Effect Value :=
  match recv with
  | .object obj =>
    followed (str δ r arg) fun s =>
    followed (PromiseAudit.species δ r obj r.regExpConstructor) fun ctor =>
    followed (readFlags δ r obj) fun flags =>
    followed (method δ ctor (.construct [recv,.string flags] ctor)) fun matcher =>
    copyIndex δ r obj matcher s flags
  | _ => ReferenceRecords.failure .typeError

theorem run_start : run δ (regExpMatchAll r recv arg) = start δ r recv arg := by
  cases recv <;> simp only [regExpMatchAll,start,requireObject,Bind.bind,pure,run_bind,
    run_done,run_raise,followed_failure,followed_success,RegExpSymbolFn.string,
    str,run_coercion,PromiseAudit.run_species,run_flags,construct,Option.getD,run_invoke,
    copyIndex,readIndex,readLength,readKey,Runtime.get,toLength,coercion_bind,coercion,
    CallAudit.followed_assoc,RegExpReplaceAudit.run_write,create,allocate_fresh,slots]

theorem start_ok {v : Value} :
    Runs δ h (regExpMatchAll r (.object obj) arg) f (.ok v) ↔
      ∃ a s b ctor c flags d matcher e i g,
        str δ r arg h a (.ok s) ∧
        PromiseAudit.species δ r obj r.regExpConstructor a b (.ok ctor) ∧
        readFlags δ r obj b c (.ok flags) ∧
        method δ ctor (.construct [.object obj,.string flags] ctor) c d (.ok matcher) ∧
        readLength δ r obj (key "lastIndex") d e (.ok i) ∧ i < 2^53 ∧
        writeIndex δ matcher (.ofInt i) e g (.ok ()) ∧
        fresh r (slots matcher s flags) g f (.ok v) := by
  rw [←run,run_start,start]
  simp only [copyIndex,followed_ok]
  constructor
  · rintro ⟨_,_,input,_,_,species,_,_,flags,_,_,made,_,_,index,_,_,set,done⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,input,species,flags,made,index,length_bound index,set,done⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,input,species,flags,made,index,_,set,done⟩
    exact ⟨_,_,input,_,_,species,_,_,flags,_,_,made,_,_,index,_,_,set,done⟩

/-- Six possible abrupt stages for an object receiver. Neither allocation
nor testing the saved flag text executes user code. -/
theorem start_error {err : Abrupt} :
    Runs δ h (regExpMatchAll r (.object obj) arg) f (.error err) ↔
      str δ r arg h f (.error err) ∨
      ∃ a s, str δ r arg h a (.ok s) ∧
      (PromiseAudit.species δ r obj r.regExpConstructor a f (.error err) ∨
      ∃ b ctor, PromiseAudit.species δ r obj r.regExpConstructor a b (.ok ctor) ∧
      (readFlags δ r obj b f (.error err) ∨
      ∃ c flags, readFlags δ r obj b c (.ok flags) ∧
      (method δ ctor (.construct [.object obj,.string flags] ctor) c f (.error err) ∨
      ∃ d matcher, method δ ctor (.construct [.object obj,.string flags] ctor) c d (.ok matcher) ∧
      (readLength δ r obj (key "lastIndex") d f (.error err) ∨
      ∃ e i, readLength δ r obj (key "lastIndex") d e (.ok i) ∧
        writeIndex δ matcher (.ofInt i) e f (.error err))))) := by
  rw [←run,run_start,start]
  simp [copyIndex,followed_error,fresh]

end Ecma262.Runtime.RegExpMatchAllAudit
