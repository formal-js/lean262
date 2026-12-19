module

public import Ecma262.Runtime.AtomicModification.Events

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AtomicModification
open Buffer Memory DataBlocks

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {h h' : Heap} {r : Realm} {v index result : Value}
    {t : Element} {a : AtomicAccess} {n : Numeric} {args : List Value}

private theorem pure_iff {u v : α} :
    Runs δ h (pure u) h' (.ok v) ↔ h' = h ∧ v = u := by
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem integer (ok : Runs δ h (validateAtomicAccessOnIntegerTypedArray r v index) h' (.ok a)) :
    a.view.element.noTear true = true := by
  unfold validateAtomicAccessOnIntegerTypedArray at ok
  obtain ⟨_,_,checked,more⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp ok
  obtain ⟨_,_,_,done⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp more
  cases done
  unfold validateIntegerTypedArray at checked
  obtain ⟨_,w,_,test⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp checked
  simp only [Bool.false_and,Bool.false_eq_true,ite_false] at test
  split at test
  · cases test; assumption
  · cases test

theorem compatible (ok : Runs δ h (atomicCoercion r t v) h' (.ok n)) :
    t.compatible n := by
  unfold atomicCoercion at ok
  split at ok
  · obtain ⟨_,_,_,done⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp ok
    cases done; assumption
  · rename_i notBig
    have no := Bool.eq_false_iff.mpr notBig
    obtain ⟨_,z,_,done⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp ok
    cases z <;> cases done <;> exact no

/-- All possible user-defined conversions, re-entry, and the second
bounds check belong to the prefix. None is part of the modifier. -/
structure Prepared (δ : Dispatch) (r : Realm) (args : List Value) (start stop : Heap)
    (a : AtomicAccess) (value : Numeric) : Prop where
  steps : ∃ h₁ h₂, Runs δ start (validateAtomicAccessOnIntegerTypedArray r
      (argument args 0) (argument args 1)) h₁ (.ok a) ∧
    Runs δ h₁ (atomicCoercion r a.view.element (argument args 2)) h₂ (.ok value) ∧
    Runs δ h₂ (revalidateAtomicAccess a) stop (.ok ())

theorem Prepared.integer (p : Prepared δ r args h h' a n) : a.view.element.noTear true = true := by
  obtain ⟨_,_,v,_⟩ := p.steps
  exact AtomicModification.integer v

theorem Prepared.compatible (p : Prepared δ r args h h' a n) : a.view.element.compatible n := by
  obtain ⟨_,_,_,v,_⟩ := p.steps
  exact AtomicModification.compatible v

theorem method_iff (kind : Kind) :
    Runs δ h (atomicMethod r kind.method args) h' (.ok result) ↔
      ∃ mid a value raw, Prepared δ r args h mid a value ∧
        Runs δ mid (getModifySetValueInBuffer a.view.buffer a.index a.view.element value
          (kind.modifier a.view.element δ.host.agent)) h' (.ok raw) ∧
        result = typedValue raw := by
  rw [dispatch]
  unfold atomicReadModifyWrite
  simp only [bind]
  constructor
  · intro run
    obtain ⟨m₁,a,access,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    obtain ⟨m₂,v,coerce,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    obtain ⟨mid,_,recheck,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    obtain ⟨_,raw,change,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp (settings.mp run)
    obtain ⟨rfl,rfl⟩ := pure_iff.mp run
    exact ⟨mid,a,v,raw,⟨m₁,m₂,access,coerce,recheck⟩,change,rfl⟩
  · rintro ⟨mid,a,v,raw,⟨_,_,access,coerce,recheck⟩,change,rfl⟩
    exact access.bind_normal (coerce.bind_normal (recheck.bind_normal
      (settings.mpr (change.bind_normal .done))))

/-- CompareExchange captures the buffer's data block after index
conversion and before the expected value and replacement conversions. -/
structure Compared (δ : Dispatch) (r : Realm) (args : List Value) (start stop : Heap)
    (a : AtomicAccess) (initial : BufferSlots) (expected value : Numeric) : Prop where
  steps : ∃ h₁ c h₂ h₃, Runs δ start (validateAtomicAccessOnIntegerTypedArray r
      (argument args 0) (argument args 1)) h₁ (.ok a) ∧
    h₁.objects a.view.buffer = some c ∧ c.buffer = some initial ∧
    Runs δ h₁ (atomicCoercion r a.view.element (argument args 2)) h₂ (.ok expected) ∧
    Runs δ h₂ (atomicCoercion r a.view.element (argument args 3)) h₃ (.ok value) ∧
    Runs δ h₃ (revalidateAtomicAccess a) stop (.ok ())

variable {initial : BufferSlots} {e : Numeric}

theorem Compared.integer (p : Compared δ r args h h' a initial e n) :
    a.view.element.noTear true = true := by
  obtain ⟨_,_,_,_,v,_⟩ := p.steps
  exact AtomicModification.integer v

theorem Compared.compatible (p : Compared δ r args h h' a initial e n) :
    a.view.element.compatible e ∧ a.view.element.compatible n := by
  obtain ⟨_,_,_,_,_,_,_,x,y,_⟩ := p.steps
  exact ⟨AtomicModification.compatible x,AtomicModification.compatible y⟩

def compareBytes (a : AtomicAccess) (initial : BufferSlots) (b : DataBlock)
    (expected value : Bytes) : Program Bytes :=
  match b with
  | .shared .. => atomicCompareExchangeInSharedBlock b a.index a.view.element.size expected value
  | .packed _ => compareExchangeLocal a.view.buffer initial.retired.length
      a.index a.view.element.size expected value

private def compareFinish (a : AtomicAccess) (initial : BufferSlots) (b : DataBlock)
    (expected value : Bytes) (le : Bool) : Program Value := do
  let raw ← compareBytes a initial b expected value
  return typedValue (← decodeElement a.view.element raw le)

private theorem compare_finish {b : DataBlock} {expected value : Bytes} {le : Bool} :
    Runs δ h (compareFinish a initial b expected value le) h' (.ok result) ↔
      ∃ (old : Bytes) (width : old.length = a.view.element.size),
        Runs δ h (compareBytes a initial b expected value) h' (.ok old) ∧
        result = typedValue (rawBytesToNumeric a.view.element old le width) := by
  unfold compareFinish
  simp only [bind]
  constructor
  · intro run
    obtain ⟨_,old,act,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    by_cases width : old.length = a.view.element.size
    · rw [decode width] at run
      obtain ⟨rfl,rfl⟩ := pure_iff.mp run
      exact ⟨old,width,act,rfl⟩
    · rw [decodeElement,dite_eq_right width] at run
      obtain ⟨_,bad,_⟩ := resolved.mp run; contradiction
  · rintro ⟨old,width,act,rfl⟩
    exact act.bind_normal (by rw [decode width]; exact .done)

theorem compare_method_iff :
    Runs δ h (atomicMethod r .compareExchange args) h' (.ok result) ↔
      ∃ mid a s e n b, ∃ (p : Compared δ r args h mid a s e n)
        (old : Bytes) (width : old.length = a.view.element.size),
        s.data = some b ∧
        Runs δ mid (compareBytes a s b (encoded δ.host.agent p.compatible.1)
          (encoded δ.host.agent p.compatible.2)) h' (.ok old) ∧
        result = typedValue (rawBytesToNumeric a.view.element old δ.host.agent.littleEndian width) := by
  change Runs δ h (atomicCompareExchange r (argument args 0) (argument args 1)
    (argument args 2) (argument args 3)) h' (.ok result) ↔ _
  unfold atomicCompareExchange
  simp only [bind]
  constructor
  · intro run
    obtain ⟨m₁,a,access,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    obtain ⟨c,s,live,found,run⟩ := buffer_iff.mp run
    obtain ⟨m₂,e,first,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    obtain ⟨m₃,n,second,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    obtain ⟨mid,_,recheck,run⟩ := Ecma262.Runtime.Conventions.bind_ok_iff.mp run
    have p : Compared δ r args h mid a s e n :=
      ⟨m₁,c,m₂,m₃,access,live,found,first,second,recheck⟩
    rw [settings,encode p.compatible.1,encode p.compatible.2] at run
    obtain ⟨b,data,run⟩ := resolved.mp run
    have endRun : Runs δ mid (compareFinish a s b (encoded δ.host.agent p.compatible.1)
        (encoded δ.host.agent p.compatible.2) δ.host.agent.littleEndian) h' (.ok result) := by
      cases b <;> exact run
    obtain ⟨old,width,act,eq⟩ := compare_finish.mp endRun
    exact ⟨mid,a,s,e,n,b,p,old,width,data,act,eq⟩
  · rintro ⟨mid,a,s,e,n,b,p,old,width,data,act,eq⟩
    obtain ⟨_,_,_,_,access,live,found,first,second,recheck⟩ := p.steps
    refine access.bind_normal ((buffer live found).mpr (first.bind_normal
      (second.bind_normal (recheck.bind_normal ?_))))
    rw [settings,encode p.compatible.1,encode p.compatible.2]
    have endRun := (compare_finish (le := δ.host.agent.littleEndian)).mpr ⟨old,width,act,eq⟩
    apply (resolve data).mpr
    cases b <;> exact endRun

end Ecma262.Runtime.AtomicModification
