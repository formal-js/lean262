module

public import Ecma262.Runtime.ArrayJoin.Public

@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}


open TemplateAudit (Exact)
variable {base : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {parts : List JSString} {cause : Option Abrupt}
local notation "dispatch" => ecmaDispatch base opts host policy

theorem nullish (skip : v = .undefined ∨ v = .null) :
    field δ r name args v = success JSString.empty := by
  rcases skip with rfl|rfl <;> rfl

theorem visit_error :
    visit δ r o name args i h final (.error err) ↔
    readAt δ o i h final (.error err) ∨
    ∃ mid x, readAt δ o i h mid (.ok x) ∧ x ≠ .undefined ∧ x ≠ .null ∧
      ((name = none ∧ str δ r x mid final (.error err)) ∨
      ∃ k, name = some k ∧
        (invoked δ r x k args mid final (.error err) ∨
        ∃ z y, invoked δ r x k args mid z (.ok y) ∧ str δ r y z final (.error err))) := by
  rw [visit,followed_error]
  apply or_congr_right
  apply exists_congr
  intro mid
  apply exists_congr
  intro x
  by_cases a : x = .undefined
  · simp [a,field,success]
  by_cases b : x = .null
  · simp [b,field,success]
  cases name <;> simp [field,a,b,followed_error]

/-- For an ordinary object, a lookup on a hole
delegates to the prototype with the initial receiver unchanged. -/
theorem lookup {c : Cell} {k : Key} (found : h.objects o = some c) (kind : c.flavor = .ordinary)
    (bare : c.typedArray = none) (miss : c.base.own k = none) (receiver : Value) :
    method dispatch o (.get k receiver) h final out ↔
    match c.base.prototype with
    | none => final = h ∧ out = .ok .undefined
    | some p => method dispatch p (.get k receiver) h final out := by
  have absent : Exact dispatch h (invoke o (.own k)) h none := by
    intro z a
    rw [StringInstances.invoke_iff found (p := .done none) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,kind,bare,ordinaryBody,miss])]
    exact ArrayInstances.done_iff
  have proto : Exact dispatch h (invoke o .getProto) h c.base.prototype := by
    intro z a
    rw [StringInstances.invoke_iff found (p := .done c.base.prototype) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,kind,bare,ordinaryBody])]
    exact ArrayInstances.done_iff
  rw [← run_invoke,run,StringInstances.invoke_iff found (p := ordinaryGet o k receiver)
    (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,kind,bare,ordinaryBody])]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind absent,ProxyAudit.exact_bind proto]
  cases c.base.prototype with
  | none => exact ArrayInstances.done_iff
  | some p =>
    change run dispatch (invoke p (.get k receiver)) h final out ↔ method dispatch p (.get k receiver) h final out
    rw [run_invoke]

/-- The Gets for all keys produced by indexKey return undefined without
mutation. Sized proves this for a concrete array-like object. -/
def Unindexed (δ : Dispatch) (h : Heap) (o : ObjectId) : Prop :=
  ∀ i {s : JSString}, Number.ToString (.ofInt (i : Nat)) decimal s →
    ∀ z out, method δ o (.get (.str s) (.object o)) h z out ↔ z = h ∧ out = .ok .undefined

theorem blank (found : Unindexed δ h o) :
    visit δ r o name args i h final out ↔ final = h ∧ out = .ok JSString.empty := by
  have get (z : Heap) (res : Outcome Value) :
      readAt δ o i h z res ↔ z = h ∧ res = .ok .undefined := by
    constructor
    · rintro ⟨s,render,read⟩
      exact (found i render _ _).mp read
    · intro eq
      obtain ⟨s,render⟩ := Number.ToString.total (.ofInt i) decimal
      exact ⟨_,render,(found i render _ _).mpr eq⟩
  simp only [visit,followed,get]
  constructor
  · rintro (⟨_,_,⟨rfl,eq⟩,read⟩ | ⟨_,⟨_,eq⟩,_⟩) <;> cases eq
    exact read
  · exact fun eq => .inl ⟨_,.undefined,⟨rfl,rfl⟩,eq⟩

theorem blank_trace (found : Unindexed δ h o) :
    Trace (visit δ r o name args) i n h final parts cause ↔
      final = h ∧ parts = List.replicate n JSString.empty ∧ cause = none := by
  induction n generalizing i parts with
  | zero =>
    constructor
    · intro trace; cases trace; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact .done
  | succ n ih =>
    constructor
    · intro trace
      cases trace with
      | stop fail => cases ((blank found).mp fail).2
      | next step tail =>
        obtain ⟨rfl,eq⟩ := (blank found).mp step
        cases eq
        obtain ⟨eq,last,e⟩ := ih.mp tail
        exact ⟨eq,by rw [last,List.replicate_succ],e⟩
    · rintro ⟨eq,parts,e⟩
      rw [parts,List.replicate_succ]
      exact .next ((blank found).mpr ⟨rfl,rfl⟩) (ih.mpr ⟨eq,rfl,e⟩)

theorem blank_result (found : Unindexed δ h o) :
    Runs δ h (ArrayFn.joinIndexedProperties r o n sep name args) final out ↔
      final = h ∧ ∃ s : JSString,
        s.val = (List.replicate (n-1) sep.val).flatten ∧ out = .ok s := by
  have onlySep (n : Nat) :
      List.intercalate sep.val ((List.replicate n JSString.empty).map Subtype.val) =
      (List.replicate (n-1) sep.val).flatten := by
    cases n with
    | zero => rfl
    | succ n =>
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.add_sub_cancel,List.replicate_succ,List.map_cons,
          List.replicate_succ (n := n),List.map_cons,List.intercalate_cons_cons]
        rw [List.replicate_succ,List.map_cons,Nat.add_sub_cancel] at ih
        rw [ih,List.replicate_succ,List.flatten_cons]
        rfl
  cases out with
  | error e =>
    rw [abrupt]
    simp [blank_trace found]
  | ok text =>
    rw [normal]
    constructor
    · rintro ⟨xs,trace,units⟩
      obtain ⟨z,rfl,_⟩ := (blank_trace found).mp trace
      exact ⟨z,text,units.trans (onlySep n),rfl⟩
    · rintro ⟨eq,s,units,done⟩
      cases done
      exact ⟨_,(blank_trace found).mpr ⟨eq,rfl,rfl⟩,units.trans (onlySep n).symm⟩

/-- A necessary bound regardless of the contents or number of holes. -/
theorem separators_fit {text : JSString}
    (done : Runs δ h (ArrayFn.joinIndexedProperties r o n sep name args) final (.ok text)) :
    (n-1) * sep.val.length < 2^53 := by
  obtain ⟨xs,trace,units⟩ := normal.mp done
  have fit := text.property
  have count : xs.length = n := trace.count
  rw [units,← rendered,length,count] at fit
  omega

/-- For a receiver with neither own nor inherited elements, the string
bound alone decides existence, with no change to the heap. -/
theorem blank_total (found : Unindexed δ h o) :
    (∃ z out, Runs δ h (ArrayFn.joinIndexedProperties r o n sep name args) z out) ↔
      (n-1) * sep.val.length < 2^53 := by
  constructor
  · rintro ⟨z,out,done⟩
    obtain ⟨_,_,_,rfl⟩ := (blank_result found).mp done
    exact separators_fit done
  · intro fit
    have size : (List.replicate (n-1) sep.val).flatten.length < 2^53 := by
      simpa [List.length_flatten,List.sum_replicate_nat] using fit
    exact ⟨h,.ok ⟨_,size⟩,(blank_result found).mpr ⟨rfl,_,rfl,rfl⟩⟩

end Ecma262.Runtime.ArrayJoin
