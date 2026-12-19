module

public import Ecma262.Runtime.RegExpExecAudit.Bounds
public import Ecma262.Runtime.PatternAudit.Ordinary

@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open RegExpInstances (OrdinaryMethods index)
open StringInstances (Query invoke_iff)
open TemplateAudit (Exact)
variable {n : Number} {w : Bool} {k : Key} {o : Outcome (Option ObjectId)}

structure Data (h : Heap) (obj : ObjectId) (c : Cell) (v : Value) (w : Bool) : Prop where
  found : h.objects obj = some c
  ordinary : c.flavor = .ordinary
  plain : c.typedArray = none
  desc : c.base.own (key "lastIndex") = some (index v w)

theorem Data.own (read : Data h obj c v w) (ordinary : OrdinaryMethods δ) :
    Query δ h (invoke obj (.own (key "lastIndex"))) (some (index v w)) := by
  have law := ordinary h.contexts obj c (.own (key "lastIndex")) read.ordinary read.plain
  rw [ordinaryBody,read.desc] at law
  exact fun _ _ => (invoke_iff read.found law).trans (Query.done _ _ _ _ _)

theorem data_get {w e kf : Bool} (live : h.objects obj = some c)
    (tag : c.flavor = .ordinary) (plain : c.typedArray = none)
    (desc : c.base.own k = some ⟨.data v w,e,kf⟩) (ordinary : OrdinaryMethods δ) :
    Query δ h (get obj k) v := by
  have law := ordinary h.contexts obj c (.own k) tag plain
  rw [ordinaryBody,desc] at law
  have own : Query δ h (invoke obj (.own k)) (some ⟨.data v w,e,kf⟩) :=
    fun _ _ => (invoke_iff live law).trans (Query.done _ _ _ _ _)
  intro f out
  rw [get,invoke_iff (p := ordinaryGet obj k (.object obj)) live
    (ordinary h.contexts obj c _ tag plain)]
  exact own.bind_iff.trans (Query.done _ _ _ _ _)

theorem Data.length (read : Data h obj c v w) (ordinary : OrdinaryMethods δ)
    {o : Outcome Nat} :
    readLength δ r obj (key "lastIndex") h f o ↔
      followed (coercion δ (toIntegerOrInfinity r.options v)) (fun x =>
        success (x.clamp (2^53-1))) h f o := by
  have same : readKey δ obj (key "lastIndex") h = success v h := by
    funext mid out
    apply propext
    rw [readKey,←run_invoke]
    exact data_get read.found read.ordinary read.plain read.desc ordinary mid out
  unfold readLength
  simp only [followed,same,success]
  grind

def update (c : Cell) (n : Number) :=
  {c with base := c.base.put (key "lastIndex") (index (.number n) true)}

theorem Data.store (read : Data h obj c v w) (ordinary : OrdinaryMethods δ) {o : Outcome Unit} :
    writeIndex δ obj n h f o ↔
      if w then f = h.set obj (update c n) ∧ o = .ok ()
      else f = h ∧ o = .error (.fault .typeError) := by
  rw [← RegExpReplaceAudit.run_write,run,set]
  have routed := ordinary h.contexts obj c (.set (key "lastIndex") (.number n) (.object obj))
    read.ordinary read.plain
  have desc := read.own ordinary
  simp only [Bind.bind,Conventions.steps_iff,invoke_iff (p := ordinarySet obj _ _ _) read.found routed,
    ordinarySet,desc.bind_iff]
  cases w
  · exact by
      constructor
      · rintro ⟨_,_,go,rest⟩; cases go; cases rest; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; exact ⟨_,_,.done,.done⟩
  · have law := ordinary h.contexts obj c (.defineOwn (key "lastIndex")
        {fields := .data (some (.number n)) none}) read.ordinary read.plain
    rw [ordinaryBody,Ordinary.defineOwnProperty,read.desc] at law
    have written : Exact δ h (write obj (update c n)) (h.set obj (update c n)) () := by
      intro last ans
      change run δ _ _ _ _ ↔ _
      rw [ReferenceRecords.run_write]
      exact ⟨fun go => go.2,fun ok => ⟨⟨c,read.found⟩,ok⟩⟩
    have change : Exact δ h (ordinarySetWithOwnDescriptor obj (key "lastIndex")
        (.number n) (.object obj) (some (index v true))) (h.set obj (update c n)) true := by
      intro last ans
      refine desc.bind_iff.trans ?_
      dsimp only [index]
      rw [invoke_iff read.found law]
      exact written.bind (f := fun _ => .done true) (.done _ _ _) _ _
    constructor
    · rintro ⟨_,_,go,rest⟩
      obtain ⟨rfl,rfl⟩ := (change _ _).mp go
      cases rest; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨_,_,change.run,.done⟩

theorem Data.numeric (read : Data h obj c (.number (.ofInt i)) w)
    (ordinary : OrdinaryMethods δ) (small : i < 2^53) {o : Outcome Nat} :
    readLength δ r obj (key "lastIndex") h f o ↔ f = h ∧ o = .ok i := by
  cases o with
  | ok _ =>
    rw [PatternAudit.read_length ordinary read.found read.ordinary read.plain read.desc small,
      Except.ok.injEq]
  | error _ =>
    obtain ⟨m,exact⟩ := Index.representable i (by omega)
    rw [read.length ordinary,Index.exact_integer exact]
    change followed (success (Extended.finite _)) _ _ _ _ ↔ _
    rw [followed_success]
    simp [success]

theorem Data.numeric_exec (read : Data h obj c (.number (.ofInt i)) w)
    (ordinary : OrdinaryMethods δ) (small : i < 2^53) (found : c.regExp = some slots) :
    intrinsic δ r obj s h f o ↔
      settle δ r obj s slots (first s slots (if needsIndex slots then i else 0)) h f o := by
  rw [intrinsic_iff]
  simp only [read.numeric ordinary small,Except.ok.injEq,reduceCtorEq,and_false,false_and,
    exists_false,or_false]
  constructor
  · rintro ⟨_,_,_,_,⟨rfl,rfl⟩,live,stored,rest⟩
    cases read.found.symm.trans live
    cases found.symm.trans stored
    exact rest
  · exact fun go => ⟨_,_,_,_,⟨rfl,rfl⟩,read.found,found,go⟩

theorem exec_string (found : h.objects obj = some c) (slot : c.regExp = some slots) :
    effect δ r .exec (.object obj) (.string s) h f out ↔
      followed (intrinsic δ r obj s) (fun result => success (project result .exec)) h f out := by
  rw [effect,object_at found,ite_eq_left (show c.regExpMatcher = true by
    simp [Cell.regExpMatcher,slot])]
  change followed (success s) _ _ _ _ ↔ _
  rw [followed_success]
  rfl

theorem test_string :
    effect δ r .test (.object obj) (.string s) h f out ↔
      followed (execute δ r obj s) (fun result => success (project result .test)) h f out := by
  change followed (success s) _ _ _ _ ↔ _
  rw [followed_success]
  rfl

/-- Whenever a write is required, a non-writable lastIndex throws even
if the new value would be SameValue to the existing value. A missing
matcher answer has no behavior and is not a failed attempt. -/
theorem Data.frozen (read : Data h obj c (.number (.ofInt i)) false)
    (ordinary : OrdinaryMethods δ) (small : i < 2^53) (found : c.regExp = some slots)
    (change : needsIndex slots = true) (available : first s slots i ≠ .blocked) :
    intrinsic δ r obj s h f o ↔ f = h ∧ o = .error (.fault .typeError) := by
  rw [read.numeric_exec ordinary small found,ite_eq_left change]
  cases chosen : first s slots i with
  | blocked => contradiction
  | miss | hit =>
    simp only [settle,save,change,ite_true,followed,read.store ordinary,reduceCtorEq]
    simp
    grind

end Ecma262.Runtime.RegExpExecAudit
