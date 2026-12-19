module

public import Ecma262.Runtime.RegExpMatchAudit.Match

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit
open ReferenceRecords RegExpReplaceAudit
open DestructuringAudit (appendValue)
open RegExpSymbolFn (fullUnicode)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj array : ObjectId} {s flags text : JSString}
  {unicode : Bool} {count next : Nat} {h mid f : Heap} {v : Value} {err : Abrupt}

/-- A successful global match consumes one execution result, gets and
stringifies its property "0", writes the string, then handles empty text. -/
def hit (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) (unicode : Bool)
    (array : ObjectId) (count : Nat) (h f : Heap) (text : JSString) : Prop :=
  ∃ result a b c, execute δ r obj s h a (.ok (some result)) ∧
    matchText δ r result a b (.ok text) ∧
    appendValue δ array count (.string text) b c (.ok ()) ∧
    advanceIfEmpty δ r obj s unicode text c f (.ok ())

theorem step_next :
    step δ r obj s unicode array count h f (.ok (.inl next)) ↔
      next = count + 1 ∧ ∃ text, hit δ r obj s unicode array count h f text := by
  rw [step,followed_ok]
  constructor
  · rintro ⟨_,_|obj,ex,rest⟩
    · exact False.elim (by cases rest.2)
    · simp only [followed_ok,success] at rest
      obtain ⟨_,_,read,_,_,write,_,_,advance,rfl,eq⟩ := rest
      cases eq
      exact ⟨rfl,_,_,_,_,_,ex,read,write,advance⟩
  · rintro ⟨rfl,_,result,_,_,_,ex,read,write,advance⟩
    refine ⟨_,_,ex,?_⟩
    simp only [followed_ok,success]
    exact ⟨_,_,read,_,_,write,_,_,advance,rfl,True.intro⟩

theorem step_last :
    step δ r obj s unicode array count h f (.ok (.inr v)) ↔
      execute δ r obj s h f (.ok none) ∧ v = answer array count := by
  rw [step,followed_ok]
  constructor
  · rintro ⟨_,_|obj,ex,rest⟩
    · obtain ⟨rfl,eq⟩ := rest
      cases eq; exact ⟨ex,rfl⟩
    · simp [followed_ok,success] at rest
  · rintro ⟨ex,rfl⟩
    exact ⟨_,_,ex,rfl,rfl⟩

/-- A raw dispatch can violate the fresh-array guarantee. Keep that
branch explicit until we establish the array frame condition. -/
def failed (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) (unicode : Bool)
    (array : ObjectId) (count : Nat) (h f : Heap) (err : Abrupt) : Prop :=
  execute δ r obj s h f (.error err) ∨
    ∃ a result, execute δ r obj s h a (.ok (some result)) ∧
      (matchText δ r result a f (.error err) ∨
      ∃ b text, matchText δ r result a b (.ok text) ∧
        (appendValue δ array count (.string text) b f (.error err) ∨
        ∃ c, appendValue δ array count (.string text) b c (.ok ()) ∧
          advanceIfEmpty δ r obj s unicode text c f (.error err)))

theorem step_error :
    step δ r obj s unicode array count h f (.error err) ↔
      failed δ r obj s unicode array count h f err := by
  rw [step,followed_error,failed]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,_|result,ex,rest⟩
    · cases rest.2
    · simp only [followed_error,success] at rest
      refine ⟨_,_,ex,?_⟩
      rcases rest with bad | ⟨_,_,read,bad|⟨_,_,write,bad|⟨_,_,_,_,eq⟩⟩⟩
      · exact .inl bad
      · exact .inr ⟨_,_,read,.inl bad⟩
      · exact .inr ⟨_,_,read,.inr ⟨_,write,bad⟩⟩
      · contradiction
  · rintro ⟨_,_,ex,rest⟩
    refine ⟨_,_,ex,?_⟩
    simp only [followed_error]
    rcases rest with bad | ⟨_,_,read,bad|⟨_,write,bad⟩⟩
    · exact .inl bad
    · exact .inr ⟨_,_,read,.inl bad⟩
    · exact .inr ⟨_,_,read,.inr ⟨_,_,write,.inl bad⟩⟩

/-- A finite prefix, in observation order. No bound on the number of
results is assumed, even with an empty input and a custom exec. -/
inductive Prefix (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (unicode : Bool) (array : ObjectId) : Nat → Heap → Heap → List JSString → Prop
  | nil : Prefix δ r obj s unicode array n h₀ h₀ []
  | cons (first : hit δ r obj s unicode array n h₀ h₁ matched)
      (tail : Prefix δ r obj s unicode array (n+1) h₁ h₂ rest) :
      Prefix δ r obj s unicode array n h₀ h₂ (matched :: rest)

theorem Prefix.then_loop {texts : List JSString} {out : Outcome Value}
    (earlier : Prefix δ r obj s unicode array count h mid texts)
    (later : Loop (step δ r obj s unicode array) (count+texts.length) mid f out) :
    Loop (step δ r obj s unicode array) count h f out := by
  induction earlier with
  | nil => exact later
  | cons first _ ih =>
    rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm _ _ 1] at later
    exact .next (step_next.mpr ⟨rfl,_,first⟩) (ih later)

theorem loop_ok :
    Loop (step δ r obj s unicode array) count h f (.ok v) ↔
    ∃ mid texts, Prefix δ r obj s unicode array count h mid texts ∧
      execute δ r obj s mid f (.ok none) ∧ v = answer array (count+texts.length) := by
  constructor
  · intro ran
    generalize eq : (Except.ok v : Outcome Value) = out at ran
    induction ran with
    | stop last =>
      cases eq
      exact ⟨_,[],.nil,step_last.mp last⟩
    | fail bad => cases eq
    | next first _ ih =>
      obtain ⟨rfl,_,done⟩ := step_next.mp first
      obtain ⟨_,_,prior,last,final⟩ := ih eq
      exact ⟨_,_,.cons done prior,last,by rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm _ _ 1]; exact final⟩
  · rintro ⟨_,_,prior,last,rfl⟩
    exact prior.then_loop (.stop (step_last.mpr ⟨last,rfl⟩))

theorem loop_error :
    Loop (step δ r obj s unicode array) count h f (.error err) ↔
    ∃ mid texts, Prefix δ r obj s unicode array count h mid texts ∧
      failed δ r obj s unicode array (count+texts.length) mid f err := by
  constructor
  · intro ran
    generalize eq : (Except.error err : Outcome Value) = out at ran
    induction ran with
    | stop last => cases eq
    | fail bad =>
      cases eq
      exact ⟨_,[],.nil,step_error.mp bad⟩
    | next first _ ih =>
      obtain ⟨rfl,_,done⟩ := step_next.mp first
      obtain ⟨_,_,prior,bad⟩ := ih eq
      exact ⟨_,_,.cons done prior,by rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm _ _ 1]; exact bad⟩
  · rintro ⟨_,_,prior,bad⟩
    exact prior.then_loop (.fail (step_error.mpr bad))

end Ecma262.Runtime.RegExpMatchAudit
