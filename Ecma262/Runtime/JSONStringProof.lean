module

public import Ecma262.Runtime.JSONStringProof.Formatting
public import Ecma262.Runtime.JSONStringProof.Raw
public import Ecma262.IndexProof

@[expose] public section

namespace Ecma262.Runtime.JSON.Serialization
open Recursion Records

variable {δ : Dispatch} {r : Realm} {h h' : Heap} {s : SerializationRecord}
  {holder : ObjectId} {k : JSString} {f : Frame}

def prepare (r : Realm) (value replacer space : Value) : Program (SerializationRecord × ObjectId) := do
  let record ← replacerRecord r replacer
  let gap ← gapString r space
  let wrapper ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow wrapper (.str JSString.empty) value
  return ({record with gap},wrapper)

theorem prepare_iff :
    Runs δ h (prepare r value replacer space) h' (.ok (s,holder)) ↔
      ∃ h₁ h₂ h₃ record gap,
        Runs δ h (replacerRecord r replacer) h₁ (.ok record) ∧
        Runs δ h₁ (gapString r space) h₂ (.ok gap) ∧
        Runs δ h₂ (ordinaryObjectCreate (some r.objectProto)) h₃ (.ok holder) ∧
        Runs δ h₃ (createDataPropertyOrThrow holder (.str JSString.empty) value) h' (.ok ()) ∧
        s = {record with gap} := by
  constructor
  · intro run
    obtain ⟨_,_,record,rest⟩ := bind_ok.mp run
    obtain ⟨_,_,gap,rest⟩ := bind_ok.mp rest
    obtain ⟨_,_,create,rest⟩ := bind_ok.mp rest
    obtain ⟨_,_,define,done⟩ := bind_ok.mp rest
    cases done
    exact ⟨_,_,_,_,_,record,gap,create,define,rfl⟩
  · rintro ⟨_,_,_,_,_,record,gap,create,define,rfl⟩
    exact .bind_normal record (.bind_normal gap (.bind_normal create (.bind_normal define .done)))

def Initialized (s : SerializationRecord) : Prop :=
  s.stack = [] ∧ s.indent = JSString.empty ∧
    ∀ keys, s.propertyList = some keys → s.replacer = none ∧ keys.Nodup

theorem replacer_initialized (init : Runs δ h (replacerRecord r replacer) h' (.ok s)) :
    Initialized s := by
  have empty : Initialized {} := ⟨rfl,rfl,by simp⟩
  cases replacer <;> try (cases init; exact empty)
  rename_i o
  rw [Replacer.object_eq] at init
  obtain ⟨_,callable,_,rest⟩ := bind_ok.mp init
  cases callable with
  | true => cases rest; exact ⟨rfl,rfl,by simp⟩
  | false =>
    obtain ⟨_,array,_,rest⟩ := bind_ok.mp rest
    cases array with
    | false => cases rest; exact empty
    | true =>
      obtain ⟨_,_,_,traverse⟩ := bind_ok.mp rest
      have path := (Replacer.scan_iff _ _).mp traverse
      obtain ⟨keys,rfl,nodup⟩ := path.nodup (by simp) rfl
      refine ⟨rfl,rfl,?_⟩
      intro xs eq; cases eq; exact ⟨rfl,nodup⟩

theorem initialized (pre : Runs δ h (prepare r value replacer space) h' (.ok (s,holder))) :
    Initialized s := by
  obtain ⟨_,_,_,_,_,record,_,_,_,rfl⟩ := prepare_iff.mp pre
  have ok := replacer_initialized record
  exact ok

def output (value : Text) : Value := (value.map Value.string).getD .undefined

def completion : Outcome Text → Outcome Value
  | .ok value => .ok (output value)
  | .error e => .error e

theorem stringify_eq (r : Realm) (value replacer space : Value) :
    stringify r value replacer space = (do
      let (record,wrapper) ← prepare r value replacer space
      return output (← serializeJSONProperty r record JSString.empty wrapper)) := by
  simp only [prepare,stringify,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    Program.bind_assoc]
  rfl

/-- Top-level characterization, including every abrupt completion. A
preparation failure precedes recursion entirely. Otherwise the witness
is an unbounded recursive derivation starting at the wrapper's empty key. -/
theorem stringify_iff {out : Outcome Value} :
    Runs δ h (stringify r value replacer space) h' out ↔
    (∃ e, Runs δ h (prepare r value replacer space) h' (.error e) ∧ out = .error e) ∨
    ∃ mid state wrapper result,
      Runs δ h (prepare r value replacer space) mid (.ok (state,wrapper)) ∧
      Recursion.Eval δ r mid (.visit state JSString.empty wrapper) h' result ∧ out = completion result := by
  simp only [stringify_eq,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl]
  rw [Conventions.question_iff,or_comm]
  apply or_congr_right
  constructor
  · rintro ⟨mid,⟨state,wrapper⟩,pre,run⟩
    rcases Conventions.question_iff.mp run with ⟨_,_,visit,done⟩ | ⟨_,fail,rfl⟩
    · cases done; exact ⟨_,_,_,_,pre,run_iff.mp visit,rfl⟩
    · exact ⟨_,_,_,_,pre,run_iff.mp fail,rfl⟩
  · rintro ⟨mid,state,wrapper,result,pre,ev,rfl⟩
    refine ⟨mid,(state,wrapper),pre,?_⟩
    cases result with
    | ok => exact .bind_normal (run_iff.mpr ev) .done
    | error => exact .bind_abrupt (run_iff.mpr ev)

/-- The child is wholly evaluated before advancing the caller. A
getter on the following member observes the heap left by this child. -/
theorem member_iff {out : Outcome Text} {p : Pending}
    (select : ∀ mid result, Runs δ h (choose r (.next f)) mid result ↔
      mid = h ∧ result = .ok (.descend p)) :
    Runs δ h (run r (.next f)) h' out ↔
      (∃ e, Runs δ h (run r (child p)) h' (.error e) ∧ out = .error e) ∨
      ∃ after v, Runs δ h (run r (child p)) after (.ok v) ∧
        ((∃ e, Runs δ after (appendMember p.parent p.name v) h' (.error e) ∧ out = .error e) ∨
         ∃ next, Runs δ after (appendMember p.parent p.name v) after (.ok next) ∧
           Runs δ after (run r (.next next)) h' out) := by
  simp only [run_iff]
  constructor
  · intro ev
    cases ev with
    | error bad | answer bad | go bad => obtain ⟨_,eq⟩ := (select _ _).mp bad; cases eq
    | childError step call =>
      obtain ⟨rfl,eq⟩ := (select _ _).mp step; cases eq; exact .inl ⟨_,call,rfl⟩
    | appendError step call bad =>
      obtain ⟨rfl,eq⟩ := (select _ _).mp step; cases eq; exact .inr ⟨_,_,call,.inl ⟨_,bad,rfl⟩⟩
    | descend step call add next =>
      obtain ⟨rfl,eq⟩ := (select _ _).mp step; cases eq
      obtain ⟨rfl,_⟩ := Effects.append_preserves add
      exact .inr ⟨_,_,call,.inr ⟨_,add,next⟩⟩
  · have start : Runs δ h (choose r (.next f)) h (.ok (.descend p)) :=
      (select _ _).mpr ⟨rfl,rfl⟩
    rintro (⟨_,fail,rfl⟩ | ⟨_,_,call,⟨_,bad,rfl⟩ | ⟨_,add,next⟩⟩)
    · exact .childError start fail
    · exact .appendError start call bad
    · exact .descend start call add next

theorem object_selection (r : Realm) (remaining : f.remaining = .object (k :: ks)) :
    choose r (.next f) = .done (.descend ⟨{f with remaining := .object ks},k⟩) := by
  rw [choose,remaining]; rfl

theorem array_selection (r : Realm) (remaining : f.remaining = .array i n) (more : i < n) :
    choose r (.next f) = (do
      let name ← indexName i
      return .descend ⟨{f with remaining := .array (i+1) n},name⟩) := by
  rw [choose,remaining]
  simp only [more,ite_true,indexName,indexKey,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

theorem object_decision (δ : Dispatch) (r : Realm) (h : Heap)
    (remaining : f.remaining = .object (k :: ks)) (mid : Heap) (result : Outcome Decision) :
    Runs δ h (choose r (.next f)) mid result ↔
      mid = h ∧ result = .ok (.descend ⟨{f with remaining := .object ks},k⟩) := by
  rw [object_selection r remaining]
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem array_decision (δ : Dispatch) (r : Realm) (h : Heap)
    (remaining : f.remaining = .array i n) (more : i < n) (bound : i < 2^53)
    (spelling : k.val = digits decimal i) (mid : Heap) (result : Outcome Decision) :
    Runs δ h (choose r (.next f)) mid result ↔
      mid = h ∧ result = .ok (.descend ⟨{f with remaining := .array (i+1) n},k⟩) := by
  have index (x : Heap) (out : Outcome Key) : Runs δ h (indexKey i) x out ↔
      x = h ∧ out = .ok (.str k) := by
    rw [Index.index_key_iff r.options.roundUp _ _ _ _ bound]
    have ok : Index.IntegerIndex r.options.roundUp (.str k) i :=
      (Index.integer_iff _ _ _).mpr ⟨⟨k,rfl,spelling⟩,bound⟩
    constructor
    · rintro ⟨rfl,key,rfl,hit⟩
      rw [Index.integer_unique_key hit ok]
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,_,rfl,ok⟩
  rw [array_selection r remaining more]
  simp only [indexName,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  constructor
  · intro run
    obtain ⟨x,answer,code,rest⟩ := Conventions.steps_iff.mp run
    obtain ⟨rfl,rfl⟩ := (index _ _).mp code
    cases rest; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .bind_normal ((index _ _).mpr ⟨rfl,rfl⟩) .done

end Ecma262.Runtime.JSON.Serialization
