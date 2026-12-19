module

public import Ecma262.Runtime.JSONAudit.Capture
public import Ecma262.Runtime.JSONAudit.Effects
public import Ecma262.Runtime.JSONAudit.Postorder

@[expose] public section

namespace Ecma262.Runtime.JSONAudit
open JSON
open WeakConstructors (enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {o fn root context result err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {s : JSString}
  {source : JSString} {value : Value}


inductive Parsed where
  | unfiltered (v : Value)
  | filtered (holder reviver : ObjectId) (snapshot : ParseRecord)

/-- Preparation ends before visiting the first property. No callback
runs while the record of the original parse is being constructed. -/
def prepareParse (r : Realm) (text reviver : Value) : Program Parsed := do
  let s ← interpret (toJSString r.options text)
  let result ← parseJSON r s
  let .object fn := reviver | return .unfiltered result.value
  unless ← isCallable (.object fn) do return .unfiltered result.value
  let holder ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow holder (.str JSString.empty) result.value
  let snapshot ← createJSONParseRecord r result.tree JSString.empty result.value
  return .filtered holder fn snapshot

def finishParse (r : Realm) : Parsed → Program Value
  | .unfiltered v => .done v
  | .filtered obj reviver record => internalizeJSONProperty r obj JSString.empty reviver (some record)

theorem factor (r : Realm) (text reviver : Value) :
    JSON.parse r text reviver = Program.bind (prepareParse r text reviver) (finishParse r) := by
  cases reviver <;> simp only [JSON.parse,prepareParse,Bind.bind,Program.bind_assoc] <;> try rfl
  apply congrArg (Program.bind _)
  funext s
  apply congrArg (Program.bind _)
  funext parsed
  apply congrArg (Program.bind _)
  funext callable
  cases callable <;> simp only [ite_true,Bool.false_eq_true,ite_false,Program.bind_assoc] <;> rfl

/-- Unbounded postorder, including the effects of callbacks that change
later properties. Propagation distinguishes a thrown completion from a
failed deletion or definition returning false. -/
def ParseEffect (δ : Dispatch) (r : Realm) (h : Heap) (text reviver : Value)
    (final : Heap) (out : Outcome Value) : Prop :=
  (∃ e, Runs δ h (prepareParse r text reviver) final (.error e) ∧ out = .error e) ∨
    (∃ v, Runs δ h (prepareParse r text reviver) final (.ok (.unfiltered v)) ∧ out = .ok v) ∨
    ∃ mid holder fn snapshot,
      Runs δ h (prepareParse r text reviver) mid (.ok (.filtered holder fn snapshot)) ∧
      Postorder.Eval δ (r,fn) mid (.visit holder JSString.empty (some snapshot)) final out

theorem parse_effect {δ : Dispatch} :
    Runs δ h (JSON.parse r text reviver) final out ↔ ParseEffect δ r h text reviver final out := by
  rw [factor,Conventions.question_iff,or_comm,ParseEffect]
  apply or_congr_right
  constructor
  · rintro ⟨_,next,go,stop⟩
    cases next with
    | unfiltered v => cases stop; exact .inl ⟨_,go,rfl⟩
    | filtered holder fn snapshot => exact .inr ⟨_,_,_,_,go,Postorder.internalize_iff.mp stop⟩
  · rintro (⟨_,go,rfl⟩|⟨_,_,_,_,go,walk⟩)
    · exact ⟨_,_,go,.done⟩
    · exact ⟨_,_,go,Postorder.internalize_iff.mpr walk⟩

def StringifyEffect (δ : Dispatch) (r : Realm) (h : Heap) (value replacer space : Value)
    (final : Heap) (out : Outcome Value) : Prop :=
  (∃ e, Runs δ h (Serialization.prepare r value replacer space) final (.error e) ∧ out = .error e) ∨
    ∃ mid state wrapper result,
      Runs δ h (Serialization.prepare r value replacer space) mid (.ok (state,wrapper)) ∧
      Serialization.Initialized state ∧
      Recursion.Eval δ r mid (.visit state JSString.empty wrapper) final result ∧
      out = Serialization.completion result

theorem stringify_effect {δ : Dispatch} :
    Runs δ h (JSON.stringify r value replacer space) final out ↔
      StringifyEffect δ r h value replacer space final out := by
  rw [Serialization.stringify_iff,StringifyEffect]
  apply or_congr_right
  constructor
  · rintro ⟨_,_,_,_,pre,tail⟩
    exact ⟨_,_,_,_,pre,Serialization.initialized pre,tail⟩
  · rintro ⟨_,_,_,_,pre,_,tail⟩
    exact ⟨_,_,_,_,pre,tail⟩

/-- Public-call boundaries reify pending faults in the method's realm
and restore the caller's context stack on both completion paths. -/
def Boundary (r : Realm) (h : Heap) (effect : Heap → Outcome Value → Prop)
    (final : Heap) : Outcome Value → Prop
  | .ok v => ∃ last, effect last (.ok v) ∧ final = {last with contexts := h.contexts}
  | .error e => ∃ mid last reason, effect mid (.error reason) ∧
      CollectionAbrupt.Published r mid reason last e ∧ final = {last with contexts := h.contexts}

theorem Link.parse_iff (link : Link r h .parse fn) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (call (.object fn) recv args) final out ↔
      Boundary r h (ParseEffect d r (enter h r fn) (argument args 0) (argument args 1)) final out := by
  dsimp only
  rw [link.observed_iff]
  cases out <;> simp only [observed,runMethod,Boundary,parse_effect]

theorem Link.stringify_iff (link : Link r h .stringify fn) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (call (.object fn) recv args) final out ↔
      Boundary r h (StringifyEffect d r (enter h r fn)
        (argument args 0) (argument args 1) (argument args 2)) final out := by
  dsimp only
  rw [link.observed_iff]
  cases out <;> simp only [observed,runMethod,Boundary,stringify_effect]

end Ecma262.Runtime.JSONAudit
